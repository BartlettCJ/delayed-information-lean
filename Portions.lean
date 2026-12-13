import LowerCost

/-! Split a pooled stock proportionally among its owners, also at dates
with coincident deposits or a zero balance. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

namespace Clock
variable {ι : Type} [Fintype ι] [LinearOrder ι] {T : ℕ} (τ : Clock ι T)
variable (k : ι → ℝ) (q : ℕ → ℝ)

def portion (i : ι) : ℕ → ℝ
  | 0 => 0
  | t+1 => if t < T then (portion i t + if t = τ.d i then k i else 0) *
      (q (t+1) / (q t + τ.deposits k t)) else 0

variable {room : ℕ → ℝ} (nn : ∀ i, 0 ≤ k i)
    (v : Ledger.Valid T room (τ.deposits k) q)

include v in
theorem portion_sum (t : ℕ) (ht : t ≤ T) : ∑ i, τ.portion k q i t = q t := by
  induction t with
  | zero => simp [portion,v.start]
  | succ t ih =>
    simp only [portion,if_pos (show t < T from ht),← sum_mul,sum_add_distrib,ih (by omega)]
    change (q t + τ.deposits k t) * (q (t+1) / (q t + τ.deposits k t)) = q (t+1)
    by_cases e : q t + τ.deposits k t = 0
    · have l := v.paid t ht
      rw [Ledger.cleared,e] at l
      rw [e,zero_mul]
      exact le_antisymm (v.nonneg _ ht) (by linarith)
    exact mul_div_cancel₀ _ e

include v nn
theorem portion_step (i : ι) (t : ℕ) :
    0 ≤ τ.portion k q i t ∧
    τ.portion k q i (t+1) ≤ τ.portion k q i t + (if t = τ.d i then k i else 0) := by
  have p (u : ℕ) : 0 ≤ τ.portion k q i u := by
    induction u with
    | zero => exact le_rfl
    | succ u ih =>
      rw [portion]
      split
      · rename_i h
        exact mul_nonneg (add_nonneg ih (ite_nonneg (nn i) le_rfl))
          (div_nonneg (v.nonneg _ h) (add_nonneg (v.nonneg _ h.le) (τ.deposits_nn k nn _)))
      exact le_rfl
  refine ⟨p t,?_⟩
  have b : 0 ≤ τ.portion k q i t + (if t = τ.d i then k i else 0) :=
    add_nonneg (p t) (ite_nonneg (nn i) le_rfl)
  rw [portion]
  split
  · rename_i h
    apply mul_le_of_le_one_right b
    have a := v.paid t h
    have g := sub_nonneg.mp a
    rcases (add_nonneg (v.nonneg _ h.le) (τ.deposits_nn k nn t)).eq_or_lt with e|e
    · rw [← e,div_zero]; norm_num
    exact (div_le_iff₀ e).mpr (by rw [one_mul]; exact g)
  exact b


omit nn v in
theorem portion_early (i : ι) (t : ℕ) (h : t ≤ τ.d i) : τ.portion k q i t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [portion,ih (by omega),show t ≠ τ.d i by omega]

theorem portion_max (i : ι) (t : ℕ) : τ.portion k q i t ≤ k i := by
  induction t with
  | zero => exact nn _
  | succ t ih =>
    apply (τ.portion_step k q nn v i t).2.trans
    by_cases e : t = τ.d i
    · rw [if_pos e,τ.portion_early k q i t e.le,zero_add]
    simpa [e] using ih

theorem portion_end (i : ι) : τ.portion k q i T = 0 := by
  have u := single_le_sum (f := fun j => τ.portion k q j T)
    (fun j _ => (τ.portion_step k q nn v j T).1) (mem_univ i)
  rw [τ.portion_sum k q v _ le_rfl,v.last] at u
  exact le_antisymm u (τ.portion_step k q nn v i T).1
end Clock
end DelayedInformation.Blocks

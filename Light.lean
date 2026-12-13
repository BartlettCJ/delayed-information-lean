import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite aggregation lower bound in natural units. Take A to be the light atoms.
No optimisation, independence, asymptotic approximation or coding assumption
enters the inequality. Multiplying both sides by 1 / log 2 gives bits.
-/

open Finset Real
namespace DelayedInformation.Light

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
variable (p : X → ℝ) (f : X → Y)

def mass (y : Y) : ℝ := ∑ x ∈ univ.filter (fun x => f x = y), p x

noncomputable def entropy {α : Type} [Fintype α] (w : α → ℝ) : ℝ :=
  -∑ x, w x * Real.log (w x)

omit [Fintype Y] in
lemma atom_le (hp : ∀ x, 0 < p x) (x : X) : p x ≤ mass p f (f x) := by
  unfold mass
  exact single_le_sum (f := p) (fun i _ => (hp i).le) (by simp)

lemma pushforward (v : Y → ℝ) :
    ∑ y, mass p f y * v y = ∑ x, p x * v (f x) := by
  rw [← sum_fiberwise univ f (fun x => p x * v (f x))]
  refine sum_congr rfl fun y _ => ?_
  unfold mass
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

lemma reciprocal_bound (hp : ∀ x, 0 < p x) (A : Finset X) :
    ∑ x ∈ A, p x * (mass p f (f x))⁻¹ ≤ (Fintype.card Y : ℝ) := by
  calc
    _ ≤ ∑ x, p x * (mass p f (f x))⁻¹ := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ A) ?_
      intro x _ _
      exact mul_nonneg (hp x).le (inv_nonneg.mpr ((hp x).le.trans (atom_le p f hp x)))
    _ = ∑ y, mass p f y * (mass p f y)⁻¹ := (pushforward p f (fun y => (mass p f y)⁻¹)).symm
    _ ≤ ∑ _y : Y, (1 : ℝ) := by
      refine sum_le_sum fun y _ => ?_
      by_cases h : mass p f y = 0
      · simp [h]
      · rw [mul_inv_cancel₀ h]
    _ = _ := by simp

theorem aggregation_lower [Nonempty Y] (hp : ∀ x, 0 < p x)
    (A : Finset X) (hq : 0 < ∑ x ∈ A, p x) :
    (∑ x ∈ A, p x * (Real.log ((∑ u ∈ A, p u) / Fintype.card Y) - Real.log (p x)))
      ≤ entropy p - entropy (mass p f) := by
  let q := ∑ x ∈ A, p x
  let c := q / (Fintype.card Y : ℝ)
  have hN : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : 0 < c := div_pos hq hN
  have aux : ∀ x, p x * (Real.log c - Real.log (p x)) ≤
      p x * (Real.log (mass p f (f x)) - Real.log (p x)) +
        (c * (p x * (mass p f (f x))⁻¹) - p x) := by
    intro x
    have hm := (hp x).trans_le (atom_le p f hp x)
    have h := Real.log_le_sub_one_of_pos (div_pos hc hm)
    rw [Real.log_div hc.ne' hm.ne', div_eq_mul_inv] at h
    nlinarith only [mul_le_mul_of_nonneg_left h (hp x).le]
  have correction : (∑ x ∈ A, (c * (p x * (mass p f (f x))⁻¹) - p x)) ≤ 0 := by
    rw [sum_sub_distrib, ← mul_sum, sub_nonpos]
    exact (mul_le_mul_of_nonneg_left (reciprocal_bound p f hp A) hc.le).trans
      (le_of_eq (div_mul_cancel₀ q hN.ne'))
  have whole : (∑ x, p x * (Real.log (mass p f (f x)) - Real.log (p x))) =
      entropy p - entropy (mass p f) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib]
    unfold entropy
    rw [pushforward p f (fun y => Real.log (mass p f y))]
    ring
  refine (sum_le_sum (s := A) (fun x _ => aux x)).trans ?_
  rw [sum_add_distrib, ← whole]
  refine (add_le_of_nonpos_right correction).trans ?_
  refine sum_le_sum_of_subset_of_nonneg (subset_univ A) ?_
  intro x _ _
  exact mul_nonneg (hp x).le (sub_nonneg.mpr (Real.log_le_log (hp x) (atom_le p f hp x)))

/-- A common light set gives a lower bound uniform over unequal state counts.
    B is the total log-cardinality budget in nats. -/
theorem separate_lower {ι : Type} [Fintype ι] (M : ι → ℕ) (hm : ∀ i, 0 < M i)
    (g : ∀ i, X → Fin (M i)) (hp : ∀ x, 0 < p x)
    (A : Finset X) (hq : 0 < ∑ x ∈ A, p x)
    (B : ℝ) (budget : ∑ i, Real.log (M i : ℝ) ≤ B) :
    (Fintype.card ι : ℝ) * (∑ x ∈ A, p x * (Real.log (∑ u ∈ A, p u) - Real.log (p x)))
      - (∑ x ∈ A, p x) * B ≤ ∑ i, (entropy p - entropy (mass p (g i))) := by
  let q := ∑ x ∈ A, p x
  let d := ∑ x ∈ A, p x * (Real.log q - Real.log (p x))
  have each (i : ι) : d - q * Real.log (M i : ℝ) ≤ entropy p - entropy (mass p (g i)) := by
    letI : NeZero (M i) := ⟨(hm i).ne'⟩
    have hi : (0 : ℝ) < M i := by exact_mod_cast hm i
    have h := aggregation_lower p (g i) hp A hq
    rw [Fintype.card_fin, Real.log_div hq.ne' hi.ne'] at h
    refine le_trans (le_of_eq ?_) h
    dsimp only [d,q]
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    ring
  refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ => each i))
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left budget hq.le) _

#print axioms aggregation_lower
#print axioms separate_lower
end DelayedInformation.Light

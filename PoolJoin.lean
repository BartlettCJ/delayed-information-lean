import LiveBalance

/-! Remove the residual part and retain it in the common account. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

namespace Window
variable {r s k : ℝ} (w : Window r s k)

def front : Window r s 0 where
  T := w.T
  a := w.a
  d := w.d
  V t := if t ≤ w.d then w.V t else 0
  dates := w.dates
  valid := w.valid
  nn t := by split <;> [exact w.nn t; exact le_rfl]
  idle t a := by simp [w.idle t a]
  finish := by simp [w.finish]
  last := by simp [w.last]
  live t a d := by simpa [d] using w.live t a d
  after t d := by simp [not_le.mpr d]
  falling t a ne := by
    split
    · next h => rw [if_pos (by omega)]; exact w.falling t a ne
    split <;> [exact w.nn t; exact le_rfl]

def rest (t : ℕ) := if t ≤ w.d then 0 else w.V t

theorem rest_sum (t : ℕ) : w.V t = w.front.V t + w.rest t := by
  simp only [front,rest]
  split <;> simp

theorem rest_step (t : ℕ) : w.rest (t+1) ≤ w.rest t + if w.d = t then k else 0 := by
  rcases lt_trichotomy t w.d with h|h|h
  · simp [rest,h.le,show t+1 ≤ w.d from h,h.ne']
  · simpa [rest,h] using w.after (w.d+1) (Nat.lt_succ_self _)
  simpa [rest,not_le.mpr h,show ¬t+1 ≤ w.d by omega,h.ne] using
    w.falling t (w.dates.trans h) h.ne'

end Window

namespace Clock
variable {ι : Type} [Fintype ι] [LinearOrder ι] {T : ℕ} (τ : Clock ι T)
    (n : ι → ℕ) (H₀ : ι → ℝ) (A : ι → Set Point) (c h κ B : ℕ → ℝ)
variable (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t)
variable (k R : ι → ℝ)
theorem join_pool (w : ∀ i, Window (n i * R i) (n i * H₀ i) (k i))
    (sw : ∀ i, (w i).T = T ∧ (w i).a = τ.a i ∧ (w i).d = τ.d i)
    (fit : ∀ t ≤ T, ∑ i, (w i).V t ≤ B t) :
    ∃ z : Front n H₀, ∃ q, z.1 = R ∧ Ledger.feasible (τ.pool n H₀ c h κ B hc hh hk) (fun _ => k) z q ∧
      Ledger.total (τ.pool n H₀ c h κ B hc hh hk) (fun _ => k) z q = ∑ i, scheduleCost (w i) c h κ := by
  let z : Front n H₀ := ⟨R,fun i => (w i).front⟩
  let q := fun t => ∑ i, (w i).rest t
  have eq (t : ℕ) (_ : t ≤ T) : ∑ i, (w i).V t = (∑ i, (z.2 i).V t) + q t := by
    unfold q
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (w i).rest_sum t
  refine ⟨z,q,rfl,⟨sw,?_⟩,(τ.cost_split n H₀ c h κ z k q w sw sw eq).symm⟩
  refine ⟨by simp [q,Window.rest],?_,?_,?_,?_⟩
  · change q T = 0
    apply sum_eq_zero
    intro i _
    have e := (w i).finish
    rw [(sw i).1] at e
    simp [Window.rest,e]
  · intro t _
    apply sum_nonneg
    intro i _
    unfold Window.rest
    split <;> [exact le_rfl; exact (w i).nn t]
  · intro t ht
    exact le_sub_iff_add_le'.mpr ((eq _ ht).symm.le.trans (fit _ ht))
  · intro t _
    apply sub_nonneg.mpr
    change q (t+1) ≤ q t + Ledger.arrivals τ.d k t
    unfold q Ledger.arrivals
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by simpa only [(sw i).2.2] using (w i).rest_step t

end Clock
end DelayedInformation.Blocks

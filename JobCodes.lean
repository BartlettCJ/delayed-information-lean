import FrontCodes

/-! Uniform square-root error for an arbitrary componentwise rate point. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {J Y : Type} [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
    {W E : J → Type} [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
    (Q : ∀ j, Source (W j)) (a : ∀ j, W j → E j) (b : (∀ j, W j) → Y)

theorem job_codes (n : ℕ) {p : Point} (mem : p ∈ componentSet Q a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      gateCodes (independent (blocks Q (m*n))) (productInputs a (m*n))
        (observe (m*n) b) (component a (m*n))
        (↑(m*n)*p.1) (↑(m*n)*componentH Q a) (↑(m*n)*(p.1-p.2))
        (√(m:ℝ)*C) (√(m:ℝ)*C) (√(m:ℝ)*C) := by
  obtain ⟨room,_,C,pos,h⟩ := component_bundled Q a b mem
  let D := C + headroom Q a + 2*log 2
  have z := headroom_nn Q a
  have p2 := log2_pos
  have d : 0 ≤ D := by unfold D; positivity
  refine ⟨(√(n:ℝ)+1)*D,by positivity,fun m hm => ?_⟩
  have l : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hm)
  have fit : (√(↑(m*n):ℝ)+1)*D ≤ √(m:ℝ)*((√(n:ℝ)+1)*D) := by
    rw [Nat.cast_mul,sqrt_mul (Nat.cast_nonneg _),← mul_assoc,mul_add √(m:ℝ) √(n:ℝ) 1,mul_one]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl l) d
  apply from_bundle Q a b room (h (m*n)).some
  · apply le_trans _ fit
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  apply le_trans _ fit
  unfold D
  have w := sqrt_nonneg (↑(m*n):ℝ)
  linarith only [mul_nonneg w p2.le,mul_nonneg w z,z]

#print axioms job_codes
end DelayedInformation.Blocks

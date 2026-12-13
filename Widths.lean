import GatePost

/-! Spare live bits are distributed monotonically. Quantisation and
time sharing can leave a small gap at the final cut. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

structure Widths {J : Type} [Fintype J] (r s : J → ℝ) (R S : ℝ) : Prop where
  nn : ∀ i, 0 ≤ r i
  le : ∀ i, r i ≤ s i
  fit : ∑ i, r i ≤ R
  total : ∑ i, s i = S

namespace Widths
variable {J : Type} [Fintype J] {r s : J → ℝ} {R S : ℝ}
    (u : Widths r s R S)

def portion (R S v : ℝ) := (v-R)/(S-R)
def width (r s : J → ℝ) (R S v : ℝ) (i : J) :=
  r i + portion R S v * (s i-r i)

omit [Fintype J] in
theorem endpoint : width r s R S R = r := by
  funext i
  simp [width,portion]

theorem portion_bounds {v : ℝ} (a : R ≤ v) (b : v ≤ S) :
    0 ≤ portion R S v ∧ portion R S v ≤ 1 ∧ portion R S v * (S-R) = v-R := by
  unfold portion
  rcases (a.trans b).eq_or_lt with e|e
  · have h := le_antisymm b (e.ge.trans a)
    simp [e,h]
  have p := sub_pos.mpr e
  exact ⟨div_nonneg (sub_nonneg.mpr a) p.le,(div_le_one p).mpr (by linarith),
    div_mul_cancel₀ _ p.ne'⟩

include u
theorem between {v : ℝ} (a : R ≤ v) (b : v ≤ S) (i : J) :
    r i ≤ width r s R S v i ∧ width r s R S v i ≤ s i := by
  obtain ⟨l,h,_⟩ := portion_bounds a b
  have e := sub_nonneg.mpr (u.le i)
  exact ⟨le_add_of_nonneg_right (mul_nonneg l e),by
    unfold width; linarith only [mul_le_of_le_one_left e h]⟩

theorem mono {v w : ℝ} (a : R ≤ w) (b : w ≤ v) (c : v ≤ S) (i : J) :
    width r s R S w i ≤ width r s R S v i :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (sub_le_sub b le_rfl) (sub_nonneg.mpr (a.trans (b.trans c))))
    (sub_nonneg.mpr (u.le i)))

theorem sum_bounds {v : ℝ} (a : R ≤ v) (b : v ≤ S) :
    v - (R - ∑ i, r i) ≤ ∑ i, width r s R S v i ∧ ∑ i, width r s R S v i ≤ v := by
  obtain ⟨l,h,e⟩ := portion_bounds a b
  unfold width
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,u.total]
  have f := sub_nonneg.mpr u.fit
  constructor <;> linarith only [e,mul_nonneg l f,mul_le_of_le_one_left f h]

end Widths
end DelayedInformation.Blocks

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Tilt

/-! Probability of a strict win from inside the unit cube. We first
obtain a lower bound by disjoint rectangles. Normalisation gives equality
on a finite design, without a separate argument for ties. -/
noncomputable section
open MeasureTheory Finset Real Filter Topology
namespace DelayedInformation.Clocks

variable {U : Type} [Fintype U] [DecidableEq U]

def cube (U : Type) := Set.univ.pi (fun _ : U => Set.Ioo (0:ℝ) 1)

omit [DecidableEq U] in
theorem cube_vol : volume (cube U) = 1 := by
  simp [cube,Real.volume_pi_Ioo]

omit [DecidableEq U] in
theorem cube_fin {s : Set (U → ℝ)} (h : s ⊆ cube U) : volume s ≠ ⊤ :=
  ne_of_lt ((measure_mono h).trans_lt (by rw [cube_vol]; simp))

def win (r : U → ℝ) (u : U) : Set (U → ℝ) :=
  {x | ∀ v, v ≠ u → r v * -log (x u) < r u * -log (x v)}

omit [DecidableEq U] in
theorem win_meas (r : U → ℝ) (u : U) : MeasurableSet (win r u) := by
  unfold win
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro v
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_lt (measurable_const.mul (Real.measurable_log.comp (measurable_pi_apply u)).neg)
    (measurable_const.mul (Real.measurable_log.comp (measurable_pi_apply v)).neg)

variable (r : U → ℝ) (u : U) (h : ℝ)
def edge (n : ℕ) (v : U) := exp (-(n:ℝ)*(h*r v))
def slab (n : ℕ) := Set.univ.pi fun v =>
  Set.Ioo (if v = u then edge r h (n+1) v else 0)
          (if v = u then edge r h n v else edge r h (n+1) v)

omit [Fintype U] in
theorem inside (hr : ∀ i, 0 ≤ r i) (hu : 0 < r u) (hh : 0 < h) (n : ℕ) :
    slab r u h n ⊆ cube U ∩ win r u := by
  intro x hx
  have b := Set.mem_univ_pi.mp hx
  have a : ∀ k v, edge r h k v ≤ 1 := fun k v => exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by simp) (mul_nonneg hh.le (hr v)))
  constructor
  · apply Set.mem_univ_pi.mpr
    intro v
    have l := b v
    by_cases e : v = u
    · simp only [if_pos e,Set.mem_Ioo] at l
      exact ⟨(exp_pos _).trans l.1,l.2.trans_le (a n v)⟩
    · simp only [if_neg e,Set.mem_Ioo] at l
      exact ⟨l.1,l.2.trans_le (a (n+1) v)⟩
  · intro v e
    have l := b u
    have t := b v
    simp only [if_true,Set.mem_Ioo] at l
    simp only [if_neg e,Set.mem_Ioo] at t
    have p := log_lt_log (exp_pos _) l.1
    have q := log_lt_log t.1 t.2
    unfold edge at q
    rw [log_exp] at p q
    linarith only [mul_le_mul_of_nonneg_left p.le (hr v),mul_lt_mul_of_pos_left q hu]

omit [Fintype U] in
theorem apart (hu : 0 < r u) (hh : 0 < h) {m n : ℕ} (hm : m < n) :
    Disjoint (slab r u h m) (slab r u h n) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have a := Set.mem_univ_pi.mp hx u
  have b := Set.mem_univ_pi.mp hy u
  simp only [if_true,Set.mem_Ioo] at a b
  have t : edge r h n u ≤ edge r h (m+1) u :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (by exact_mod_cast hm : ((m+1:ℕ):ℝ) ≤ n))
      (mul_pos hh hu).le)
  exact (not_lt_of_ge t) (a.1.trans b.2)

theorem slab_vol (hu : 0 < r u) (hh : 0 < h) (n : ℕ) :
    volume.real (slab r u h n) =
      (exp (h*r u) - 1) * exp (-h * ∑ j, r j) ^ (n+1) := by
  have z : edge r h n u = exp (h*r u) * edge r h (n+1) u := by
    unfold edge
    rw [← exp_add,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  have p : 1 < exp (h*r u) := one_lt_exp_iff.mpr (mul_pos hh hu)
  rw [measureReal_def,slab,Real.volume_pi_Ioo_toReal]
  · have t : exp (-h * ∑ j, r j) ^ (n+1) = ∏ j, edge r h (n+1) j := by
      rw [← exp_nat_mul,mul_sum,mul_sum,exp_sum]
      apply prod_congr rfl
      intro j _
      unfold edge
      congr 1
      ring
    rw [t,← mul_prod_erase _ _ (mem_univ u),
      ← mul_prod_erase _ (edge r h (n+1)) (mem_univ u),← mul_assoc]
    apply congrArg₂ (· * ·)
    · simp only [if_true,z,sub_mul,one_mul]
    · apply prod_congr rfl
      intro j hj
      simp [ne_of_mem_erase hj]
  · intro v
    by_cases e : v = u
    · subst v
      simp only [if_true,z]
      exact le_mul_of_one_le_left (exp_pos _).le p.le
    · simp only [if_neg e]
      exact (exp_pos _).le

end DelayedInformation.Clocks

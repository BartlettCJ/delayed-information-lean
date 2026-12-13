import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Gaussian half-line integrals. The two recurrences are the
Stein equations for the absolute moment and its skewness correction. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace DelayedInformation.Blocks.Stein

def weight (k : ℕ) (x t : ℝ) := t^k * exp (-(1/2:ℝ)*t^2 - x*t)
def M (k : ℕ) (x : ℝ) := ∫ t in Ioi (0:ℝ), weight k x t

theorem gaussian : M 0 0 = √(π / (1/2)) / 2 := by
  simpa only [M,weight,pow_zero,one_mul,zero_mul,sub_zero] using integral_gaussian_Ioi (1/2)

theorem weight_ok (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (weight k x) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)
    (show (-1:ℝ) < k by linarith [Nat.cast_nonneg (α:=ℝ) k])
  simp only [rpow_natCast] at h
  apply Integrable.mono' h
  · exact (show Continuous (weight k x) by unfold weight; fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  have hp : 0 < t := ht
  rw [Real.norm_eq_abs,weight,abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_self _ (mul_nonneg hx hp.le)))
    (by positivity)

theorem m_pos (k : ℕ) (x : ℝ) : 0 ≤ M k x := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  have hp : 0 < t := ht
  unfold weight
  positivity

theorem weight_limit (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (weight k x) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_pow_mul_exp_neg_atTop_nhds_zero k)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    unfold weight
    positivity
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  have hp : 0 ≤ t := by linarith
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
  apply exp_le_exp.mpr
  nlinarith [mul_nonneg hx hp]

theorem m_rec (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    M (k+1) x + x*M k x = k*M (k-1) x + (0:ℝ)^k := by
  let d := fun t => (k:ℝ)*weight (k-1) x t - weight (k+1) x t - x*weight k x t
  have der (t : ℝ) (_ : t ∈ Ici (0:ℝ)) : HasDerivAt (weight k x) (d t) t := by
    have e : HasDerivAt (fun t : ℝ => -(1/2:ℝ)*t^2 - x*t) (-t-x) t := by
      convert (((hasDerivAt_id' t).pow 2).const_mul (-(1/2:ℝ))).sub
        ((hasDerivAt_id' t).const_mul x) using 1
      norm_num
      ring
    unfold weight
    convert ((hasDerivAt_id' t).pow k).mul e.exp using 1
    unfold d weight
    rw [pow_succ]
    ring
  have ia := (weight_ok (k-1) hx).const_mul (k:ℝ)
  have ib := weight_ok (k+1) hx
  have ic := (weight_ok k hx).const_mul x
  have a := integral_Ioi_of_hasDerivAt_of_tendsto' der ((ia.sub ib).sub ic) (weight_limit k hx)
  unfold d at a
  erw [integral_sub (ia.sub ib) ic,integral_sub ia ib,integral_const_mul,integral_const_mul] at a
  have u : weight k x 0 = (0:ℝ)^k := by simp [weight]
  rw [u] at a
  unfold M
  linarith only [a]

theorem m_first {x : ℝ} (hx : 0 ≤ x) : M 1 x + x*M 0 x = 1 := by
  simpa using m_rec 0 hx

theorem m_second {x : ℝ} (hx : 0 ≤ x) : M 4 x + x*M 3 x = 3*M 2 x := by
  have u := m_rec 3 hx
  norm_num at u
  exact u

#print axioms m_rec
end DelayedInformation.Blocks.Stein

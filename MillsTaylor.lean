import Mills
import ExpTaylor

/-! Uniform Taylor estimates for Gaussian half-line moments. -/
noncomputable section
open Real Set MeasureTheory
namespace DelayedInformation.Blocks.Stein

theorem pointwise (k : ℕ) {x d t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ x+d) (ht : 0 < t) :
    |weight k (x+d) t - weight k x t| ≤ |d| * weight (k+1) 0 t ∧
    |weight k (x+d) t - weight k x t + d * weight (k+1) x t| ≤ d^2 * weight (k+2) 0 t ∧
    |weight k (x+d) t - weight k x t + d * weight (k+1) x t - d^2/2 * weight (k+2) x t| ≤
      |d|^3 * weight (k+3) 0 t := by
  let a := -(1/2:ℝ)*t^2
  have bound (s) (hs : s ∈ Icc (0:ℝ) 1) : a - x*t + (-d*t)*s ≤ a := by
    have u : 0 ≤ x + d*s := by nlinarith [mul_nonneg hy hs.1,mul_nonneg hx (sub_nonneg.mpr hs.2)]
    linarith [mul_nonneg u ht.le]
  obtain ⟨u,v,w⟩ := exp_taylor _ _ _ bound
  have eq : a - x*t + -d*t = a - (x+d)*t := by ring
  rw [eq,abs_mul,abs_neg,abs_of_pos ht] at u
  rw [eq] at v
  rw [eq,abs_mul,abs_neg,abs_of_pos ht] at w
  have m {b c : ℝ} (e : |b| ≤ c) : |t^k * b| ≤ t^k * c := by
    rw [abs_mul,abs_of_pos (pow_pos ht k)]
    exact mul_le_mul_of_nonneg_left e (by positivity)
  simp only [weight,pow_add,zero_mul,sub_zero]
  unfold a at u v w
  refine ⟨?_,?_,?_⟩
  · convert m u using 1 <;> ring_nf
  · convert m v using 1 <;> ring_nf
  · convert m w using 1 <;> ring_nf

theorem abs_mean {u v : ℝ → ℝ} (i : IntegrableOn u (Ioi 0)) (j : IntegrableOn v (Ioi 0))
    (h : ∀ t, 0 < t → |u t| ≤ v t) :
    |∫ t in Ioi (0:ℝ), u t| ≤ ∫ t in Ioi (0:ℝ), v t := by
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae i.abs j
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  exact h t ht

theorem moments (k : ℕ) {x d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ x+d) :
    |M k (x+d) - M k x| ≤ |d| * M (k+1) 0 ∧
    |M k (x+d) - M k x + d * M (k+1) x| ≤ d^2 * M (k+2) 0 ∧
    |M k (x+d) - M k x + d * M (k+1) x - d^2/2 * M (k+2) x| ≤
      |d|^3 * M (k+3) 0 := by
  have a := weight_ok k hy
  have b := weight_ok k hx
  have c := (weight_ok (k+1) hx).const_mul d
  have e := (weight_ok (k+2) hx).const_mul (d^2/2)
  have u := abs_mean (a.sub b) ((weight_ok (k+1) le_rfl).const_mul |d|)
    (fun t h => (pointwise k hx hy h).1)
  have v := abs_mean ((a.sub b).add c) ((weight_ok (k+2) le_rfl).const_mul (d^2))
    (fun t h => (pointwise k hx hy h).2.1)
  have w := abs_mean (((a.sub b).add c).sub e) ((weight_ok (k+3) le_rfl).const_mul (|d|^3))
    (fun t h => (pointwise k hx hy h).2.2)
  simp only [Pi.sub_apply,Pi.add_apply] at u v w
  erw [integral_sub a b,integral_const_mul] at u
  erw [integral_add (a.sub b) c,integral_sub a b,integral_const_mul,integral_const_mul] at v
  erw [integral_sub ((a.sub b).add c) e,integral_add (a.sub b) c,integral_sub a b,
    integral_const_mul,integral_const_mul,integral_const_mul] at w
  exact ⟨u,v,w⟩

theorem m_le_zero (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : M k x ≤ M k 0 := by
  apply integral_mono_ae (weight_ok k hx) (weight_ok k le_rfl)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  have p : 0 < t := ht
  simp only [weight,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_self _ (by positivity))) (by positivity)

#print axioms moments
end DelayedInformation.Blocks.Stein

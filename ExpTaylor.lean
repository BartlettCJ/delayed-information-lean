import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Real Set
namespace DelayedInformation.Blocks.Stein

theorem increment (f g : ℝ → ℝ) (d : ∀ x, HasDerivAt f (g x) x)
    {s B : ℝ} (hs : 0 ≤ s) (e : ∀ r ∈ Icc (0:ℝ) s, |g r| ≤ B) :
    |f s - f 0| ≤ s * B := by
  rcases hs.eq_or_lt with eq|lt
  · rw [← eq,sub_self,abs_zero,zero_mul]
  obtain ⟨r,hr,u⟩ := exists_hasDerivAt_eq_slope f g lt
    (continuous_iff_continuousAt.mpr (fun x => (d x).continuousAt)).continuousOn (fun x _ => d x)
  rw [sub_zero] at u
  rw [← (eq_div_iff lt.ne').mp u,abs_mul,abs_of_pos lt,mul_comm]
  exact mul_le_mul_of_nonneg_left (e r ⟨hr.1.le,hr.2.le⟩) hs

theorem exp_taylor (a b c : ℝ) (h : ∀ s ∈ Icc (0:ℝ) 1, a + b*s ≤ c) :
    |exp (a+b) - exp a| ≤ |b| * exp c ∧
    |exp (a+b) - exp a - b*exp a| ≤ b^2 * exp c ∧
    |exp (a+b) - exp a - b*exp a - b^2/2*exp a| ≤ |b|^3 * exp c := by
  let f := fun s : ℝ => exp (a+b*s)
  have df (s : ℝ) : HasDerivAt f (b*f s) s := by
    rw [mul_comm]
    simpa only [f,mul_one] using (((hasDerivAt_id' s).const_mul b).const_add a).exp
  have a1 (s : ℝ) (u : s ∈ Icc (0:ℝ) 1) : |f s - f 0| ≤ |b| *exp c := by
    refine (increment f _ df u.1 (B:=|b| *exp c) ?_).trans
      (mul_le_of_le_one_left (by positivity) u.2)
    intro r hr
    rw [abs_mul,abs_of_pos (show 0 < f r from exp_pos _)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (h r ⟨hr.1,hr.2.trans u.2⟩)) (abs_nonneg _)
  let p := fun s : ℝ => f s - f 0 - s*(b*f 0)
  have dp (s : ℝ) : HasDerivAt p (b*(f s - f 0)) s := by
    convert ((df s).sub_const (f 0)).sub ((hasDerivAt_id' s).mul_const (b*f 0)) using 1
    ring
  have a2 (s : ℝ) (u : s ∈ Icc (0:ℝ) 1) : |p s| ≤ b^2*exp c := by
    have b0 : p 0 = 0 := by simp [p]
    rw [← sub_zero (p s),← b0]
    refine (increment p _ dp u.1 (B:=b^2*exp c) ?_).trans
      (mul_le_of_le_one_left (by positivity) u.2)
    intro r hr
    rw [abs_mul]
    simpa only [← mul_assoc,← sq,sq_abs] using mul_le_mul_of_nonneg_left
      (a1 r ⟨hr.1,hr.2.trans u.2⟩) (abs_nonneg b)
  let q := fun s : ℝ => p s - s^2*(b^2/2*f 0)
  have dq (s : ℝ) : HasDerivAt q (b*p s) s := by
    convert (dp s).sub (((hasDerivAt_id' s).pow 2).mul_const (b^2/2*f 0)) using 1
    unfold p
    norm_num
    ring
  have a3 : |q 1 - q 0| ≤ 1*(|b|^3*exp c) := by
    apply increment q _ dq (by norm_num)
    intro r hr
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (a2 r hr) (abs_nonneg _)).trans_eq
    rw [pow_succ |b| 2,sq_abs]
    ring
  simpa [q,p,f] using And.intro (a1 1 (by simp)) (And.intro (a2 1 (by simp)) a3)

#print axioms exp_taylor
end DelayedInformation.Blocks.Stein

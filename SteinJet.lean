import SteinSum

/-! A second Stein test removes the third moment. All estimates are
uniform, including when one resampled step crosses the origin. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks.Stein

structure Jet (μ A : ℝ) where
  f : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  g : ℝ → ℝ
  r : ℝ → ℝ
  price : 0 ≤ A
  first : ∀ x, x*f x - p x = 1 - μ*|x|
  second : ∀ x, x*g x - r x = 3*q x
  approx : ∀ (t d h : ℝ), |d| ≤ h →
    let B := A * (h + near h t)
    |f (t+d) - f t - d*p t - d^2/2*q t| ≤ d^2*B ∧
    |p (t+d) - p t - d*q t| ≤ |d| *B ∧
    |q (t+d) - q t| ≤ B ∧
    |g (t+d) - g t - d*r t| ≤ |d| *B ∧
    |r (t+d) - r t| ≤ B

variable {Ω : Type} [Fintype Ω] {P : Source Ω} {z : Ω → ℝ} {n : ℕ} {v h μ A : ℝ}
variable (J : Jet μ A)

theorem Steps.var_pos (s : Steps P z n v h) : 0 < v := by
  by_contra! hv
  have u := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) hv
  rw [s.norm] at u
  norm_num at u

theorem Steps.third (s : Steps P z n v h) : |avg P (fun a => z a ^ 3)| ≤ v*h := by
  rw [← s.var,← avg_right]
  apply abs_le.mpr
  have h1 (a) : |z a ^ 3| ≤ z a ^ 2 * h := by
    rw [pow_succ,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (s.size a) (sq_nonneg _)
  constructor
  · have u := avg_le P fun a => (abs_le.mp (h1 a)).1
    simpa only [avg,mul_neg,sum_neg_distrib] using u
  · exact avg_le P fun a => (abs_le.mp (h1 a)).2

def correction (n : ℕ) (P : Source Ω) (z : Ω → ℝ) :=
  n * avg P (fun a => z a ^ 3) / 6

theorem Steps.correct (s : Steps P z n v h) :
    |correction n P z| ≤ h ∧ 3*v*correction n P z = avg P (fun a => z a ^ 3)/2 := by
  unfold correction
  constructor
  · rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (by norm_num : (0:ℝ) < 6)]
    have e := mul_le_mul_of_nonneg_left s.third (Nat.cast_nonneg (α:=ℝ) n)
    rw [← mul_assoc,s.norm] at e
    linarith only [e,s.pos]
  · linear_combination avg P (fun a => z a ^ 3) / 2 * s.norm

def probe (c : ℝ) (x : ℝ) := J.f x + c*J.g x
def target (c : ℝ) (x : ℝ) := J.p x + c*J.r x + 3*c*J.q x
def model (c v t d : ℝ) :=
    d * (J.f t + c*J.g t) + d^2 * (J.p t + c*J.r t) +
    d^3 * (J.q t/2) - v*(J.p t + c*J.r t + 3*c*J.q t) - d * (v*J.q t)

theorem model_zero (s : Steps P z n v h) (t : ℝ) :
    avg P (fun a => model J (correction n P z) v t (z a)) = 0 := by
  simp only [model,avg_sub,avg_add,avg_right,avg_const,s.zero,s.var]
  linear_combination -J.q t * s.correct.2

theorem approx_test {c t d : ℝ} (hh : |d| ≤ h) (hv : 0 ≤ v) (hc : |c| ≤ h) :
    |test v (probe J c) (target J c) t d - model J c v t d| ≤
      (2*h*d^2 + 5*h*v)*(A * (h + near h t)) := by
  let B := A * (h + near h t)
  have hp := (abs_nonneg _).trans hh
  have hn : 0 ≤ near h t := by unfold near; split <;> norm_num
  have hb : 0 ≤ B := mul_nonneg J.price (add_nonneg hp hn)
  obtain ⟨a,b,k,u,w⟩ := J.approx t d h hh
  let F := J.f (t+d) - J.f t - d*J.p t - d^2/2*J.q t
  let G := J.g (t+d) - J.g t - d*J.r t
  let D := J.p (t+d) - J.p t - d*J.q t
  let E := J.r (t+d) - J.r t
  let Q := J.q (t+d) - J.q t
  have fa : |d*F| ≤ h*(d^2*B) := by
    rw [abs_mul]
    exact mul_le_mul hh a (abs_nonneg _) hp
  have ga : |c*(d*G)| ≤ h*(d^2*B) := by
    rw [abs_mul,abs_mul]
    apply mul_le_mul hc _ (by positivity) hp
    simpa only [B,G,← mul_assoc,← sq,sq_abs] using mul_le_mul_of_nonneg_left u (abs_nonneg d)
  have da : |v*D| ≤ v*(h*B) := by
    rw [abs_mul,abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_right hh hb)) hv
  have ea : |v*(c*E)| ≤ v*(h*B) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hc w (abs_nonneg _) hp) hv
  have qa : |(3*v)*(c*Q)| ≤ 3*v*(h*B) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 3*v by positivity),abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hc k (abs_nonneg _) hp) (by positivity)
  have eq : test v (probe J c) (target J c) t d - model J c v t d =
      d*F + c*(d*G) - v*D - v*(c*E) - (3*v)*(c*Q) := by
    unfold test probe target model F G D E Q
    ring
  rw [eq]
  change _ ≤ (2*h*d^2 + 5*h*v)*B
  rw [abs_le] at fa ga da ea qa ⊢
  constructor <;> linarith only [fa.1,fa.2,ga.1,ga.2,da.1,da.2,ea.1,ea.2,qa.1,qa.2]

theorem mean_abs_le {f g : Ω → ℝ} (a : ∀ x, |f x| ≤ g x) : |avg P f| ≤ avg P g := by
  apply abs_le.mpr
  have e := avg_le P fun x => (abs_le.mp (a x)).1
  exact ⟨by simpa only [avg,mul_neg,sum_neg_distrib] using e,
    avg_le P fun x => (abs_le.mp (a x)).2⟩

theorem one_step (s : Steps P z n v h) (t : ℝ) :
    |avg P (fun a => test v (probe J (correction n P z)) (target J (correction n P z)) t (z a))| ≤
       7*h*A*(v*h + v*near h t) := by
  have e := mean_abs_le (P:=P) (fun a =>
    approx_test J (t:=t) (s.size a) s.var_pos.le s.correct.1)
  rw [avg_sub,model_zero J s,sub_zero,avg_right,avg_add,avg_scale,s.var,avg_const] at e
  exact e.trans_eq (by ring)

include J in
theorem sharp (s : Steps P z n v h) :
    |1 - μ * avg (iid P n) (fun x => |sumAt z n x|)| ≤ 21*A*h^2 := by
  let c := correction n P z
  have e := stein_sum P z v s.norm (probe J c) (target J c)
  have id (y : ℝ) : y * probe J c y - target J c y = 1 - μ*|y| := by
    unfold probe target
    linear_combination J.first y + c * J.second y
  simp_rw [id] at e
  rw [avg_sub,avg_scale,avg_const] at e
  rw [← e]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (fun (i : Fin n) _ =>
    mean_abs_le (P:=iid P n) (fun x => one_step J s (omitAt z i x)))).trans ?_
  simp_rw [avg_scale (iid P n) (7*h*A),avg_add,avg_const]
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc (n:ℝ),s.norm,one_mul]
  have u := mul_le_mul_of_nonneg_left (s.strip 0) (show 0 ≤ 7*h*A by
    have := s.pos
    have := J.price
    positivity)
  simp only [sub_zero] at u
  linarith only [u]

#print axioms sharp
end DelayedInformation.Blocks.Stein

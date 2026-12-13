import GaussianJet

/-! A shifted test controls the mass on either side of a threshold.
The sign convention counts ties on the upper side. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks.Stein

def L := M 1 0 + M 2 0

theorem localL : M 1 0 = 1 ∧ 0 < L ∧ M 1 0 ≤ L ∧ M 2 0 ≤ L := by
  have a := m_first (le_refl (0:ℝ))
  have b := m_pos 2 0
  unfold L
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def tailFn (x : ℝ) := M 0 |x|
def slopeFn (x : ℝ) := side x * (-M 1 |x|)

theorem sign_eq (x : ℝ) : x * tailFn x - slopeFn x = side x := by
  unfold tailFn slopeFn
  linear_combination side x * m_first (abs_nonneg x) - M 0 |x| * (side_eq x).1

theorem signTaylor (t d h : ℝ) (hd : |d| ≤ h) :
    let B := 2*L * (h + near h t)
    |tailFn (t+d) - tailFn t - d*slopeFn t| ≤ |d| *B ∧
    |slopeFn (t+d) - slopeFn t| ≤ B := by
  intro B
  obtain ⟨_,p,a,b⟩ := localL
  have u : 0 ≤ h := (abs_nonneg _).trans hd
  have v : 0 ≤ near h t := by unfold near; split <;> norm_num
  have w : |d| *M 2 0 ≤ B := by
    unfold B
    nlinarith [mul_le_mul hd b (m_pos _ _) u,mul_nonneg p.le v]
  by_cases he : side (t+d) = side t
  · have et : side t * d = |t+d| - |t| := by
      have k := (side_eq (t+d)).2
      rw [he] at k
      linarith only [k,(side_eq t).2]
    have f := (moments 0 (abs_nonneg t) (d:=side t*d) (by rw [et]; linarith [abs_nonneg (t+d)])).2.1
    rw [show |t| + side t * d = |t+d| by linarith only [et],
      ← sq_abs (side t*d),abs_mul,side_abs,one_mul] at f
    have e := mul_le_mul_of_nonneg_left w (abs_nonneg d)
    rw [← mul_assoc,← sq] at e
    refine ⟨?_,?_⟩
    · unfold tailFn slopeFn
      convert f.trans e using 1; ring_nf
    · rw [slopeFn,slopeFn,he,← mul_sub,abs_mul,side_abs,one_mul,neg_sub_neg,abs_sub_comm]
      have g := lipschitz_m 1 t (t+d)
      rw [add_sub_cancel_left] at g
      exact g.trans w
  have c : |t| ≤ h := by
    unfold side at he
    split_ifs at he <;> first | contradiction | rw [abs_le] at hd ⊢; constructor <;> linarith
  have ww : 2*L ≤ B := by unfold B; rw [near,if_pos c]; nlinarith
  have l (x) : |slopeFn x| ≤ L := by
    rw [slopeFn,abs_mul,side_abs,one_mul,abs_neg,abs_of_nonneg (m_pos _ _)]
    exact (m_le_zero _ (abs_nonneg x)).trans a
  have g := lipschitz_m 0 t (t+d)
  rw [add_sub_cancel_left] at g
  refine ⟨(abs_sub _ _).trans ?_,(abs_sub _ _).trans ((add_le_add (l _) (l _)).trans (by linarith))⟩
  rw [abs_mul]
  unfold tailFn
  exact (add_le_add g (mul_le_mul_of_nonneg_left (l t) (abs_nonneg d))).trans
    (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg d))

variable {Ω : Type} [Fintype Ω] {P : Source Ω} {z : Ω → ℝ} {n : ℕ} {v h : ℝ}

theorem sign_step (s : Steps P z n v h) (c t : ℝ) :
    |avg P (fun a => test v (fun x => tailFn (x-c)) (fun x => slopeFn (x-c)) t (z a))| ≤
      4*L*(v*h + v*near h (t-c)) := by
  let B := 2*L*(h+near h (t-c))
  let poly := fun d => d*tailFn (t-c) + d^2*slopeFn (t-c) - v*slopeFn (t-c)
  have eq : avg P (fun a => poly (z a)) = 0 := by
    simp only [poly,avg_sub,avg_add,avg_right,avg_const,s.var,s.zero,zero_mul,zero_add,sub_self]
  have a (d : ℝ) (hd : |d| ≤ h) :
      |test v (fun x => tailFn (x-c)) (fun x => slopeFn (x-c)) t d - poly d| ≤ (d^2+v)*B := by
    obtain ⟨u,w⟩ := signTaylor (t-c) d h hd
    have e := mul_le_mul_of_nonneg_left u (abs_nonneg d)
    rw [← abs_mul,← mul_assoc,← sq,sq_abs] at e
    have l := mul_le_mul_of_nonneg_left w s.var_pos.le
    rw [← abs_of_pos s.var_pos,← abs_mul,abs_of_pos s.var_pos] at l
    have id : test v (fun x => tailFn (x-c)) (fun x => slopeFn (x-c)) t d - poly d =
        d*(tailFn (t-c+d) - tailFn (t-c) - d*slopeFn (t-c)) -
        v*(slopeFn (t-c+d) - slopeFn (t-c)) := by
      simp only [test,poly]
      rw [show t+d-c = t-c+d by ring]
      ring
    rw [id,add_mul]
    exact (abs_sub _ _).trans (add_le_add e l)
  have w := mean_abs_le (P:=P) (fun x => a (z x) (s.size x))
  rw [avg_sub,eq,sub_zero,avg_right,avg_add,s.var,avg_const] at w
  unfold B at w
  exact w.trans_eq (by ring)

theorem Steps.shift (s : Steps P z n v h) (c : ℝ) :
    |avg (iid P n) (fun x => side (sumAt z n x - c)) +
      c * avg (iid P n) (fun x => tailFn (sumAt z n x - c))| ≤ 12*L*h := by
  have e := stein_sum P z v s.norm (fun x => tailFn (x-c)) (fun x => slopeFn (x-c))
  have eq (x : ℝ) : x*tailFn (x-c) - slopeFn (x-c) =
      side (x-c) + c*tailFn (x-c) := by linarith only [sign_eq (x-c)]
  simp_rw [eq] at e
  rw [avg_add,avg_scale] at e
  rw [← e]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (fun (i : Fin n) _ =>
    mean_abs_le (P:=iid P n) (fun x => sign_step s c (omitAt z i x)))).trans ?_
  simp_rw [avg_scale (iid P n) (4*L),avg_add,avg_const]
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc (n:ℝ),s.norm,one_mul]
  have u := mul_le_mul_of_nonneg_left (s.strip c) (show 0 ≤ 4*L by
    have := localL.2.1
    positivity)
  linarith only [u]

#print axioms Steps.shift
end DelayedInformation.Blocks.Stein

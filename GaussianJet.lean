import MillsTaylor
import SteinJet

/-! Join the two smooth tests at zero. A jump in a derivative costs
one extra indicator on the strip within a step of the origin. -/
noncomputable section
open Real
namespace DelayedInformation.Blocks.Stein

def side (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
def testF (x : ℝ) := side x * (M 0 |x| - M 0 0)
def testP (x : ℝ) := -M 1 |x|
def testQ (x : ℝ) := side x * M 2 |x|
def testG (x : ℝ) := M 3 |x|
def testR (x : ℝ) := side x * (-M 4 |x|)
def scaleM := M 2 0 + M 3 0 + M 4 0 + M 5 0

theorem scale_info : 0 ≤ scaleM ∧ M 2 0 ≤ scaleM ∧ M 3 0 ≤ scaleM ∧
    M 4 0 ≤ scaleM ∧ M 5 0 ≤ scaleM := by
  unfold scaleM
  have a := m_pos 2 0
  have b := m_pos 3 0
  have c := m_pos 4 0
  have d := m_pos 5 0
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem side_abs (x : ℝ) : |side x| = 1 := by unfold side; split <;> simp

theorem side_eq (x : ℝ) : side x * |x| = x ∧ x * side x = |x| := by
  unfold side
  split
  · next h => simp [abs_of_nonneg h]
  · next h => simp [abs_of_neg (lt_of_not_ge h)]

theorem eq_first (x : ℝ) : x*testF x - testP x = 1 - M 0 0*|x| := by
  rw [testF,testP,← mul_assoc,(side_eq x).2]
  linarith only [m_first (abs_nonneg x)]

theorem eq_second (x : ℝ) : x*testG x - testR x = 3*testQ x := by
  unfold testG testR testQ
  linear_combination side x * m_second (abs_nonneg x) - M 3 |x| * (side_eq x).1

theorem q_bound (x : ℝ) : |testQ x| ≤ scaleM := by
  rw [testQ,abs_mul,side_abs,one_mul,abs_of_nonneg (m_pos _ _)]
  exact (m_le_zero _ (abs_nonneg _)).trans scale_info.2.1

theorem r_bound (x : ℝ) : |testR x| ≤ scaleM := by
  rw [testR,abs_mul,side_abs,one_mul,abs_neg,abs_of_nonneg (m_pos _ _)]
  exact (m_le_zero _ (abs_nonneg _)).trans scale_info.2.2.2.1

theorem lipschitz_m (k : ℕ) (x y : ℝ) :
    |M k |y| - M k (|x|)| ≤ |y-x| * M (k+1) 0 := by
  have e := (moments k (abs_nonneg x) (d:= |y| - |x|) (by
    linarith [abs_nonneg y])).1
  rw [show |x| + (|y| - |x|) = |y| by ring] at e
  exact e.trans (mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le _ _) (m_pos _ _))

theorem p_lip (x y : ℝ) : |testP y - testP x| ≤ |y-x| * scaleM := by
  rw [testP,testP,neg_sub_neg,abs_sub_comm]
  exact (lipschitz_m 1 x y).trans (mul_le_mul_of_nonneg_left scale_info.2.1 (abs_nonneg _))

theorem g_lip (x y : ℝ) : |testG y - testG x| ≤ |y-x| * scaleM :=
  (lipschitz_m 3 x y).trans (mul_le_mul_of_nonneg_left scale_info.2.2.2.1 (abs_nonneg _))

theorem at_origin (x : ℝ) : |testF x - x * testP 0| ≤ x^2 * scaleM := by
  have a := (moments 0 (le_refl (0:ℝ)) (d:=|x|) (by simp)).2.1
  rw [zero_add,sq_abs] at a
  have e : testF x - x * testP 0 = side x * (M 0 |x| - M 0 0 + |x| * M 1 0) := by
    rw [testF,testP,abs_zero,mul_add (side x),← mul_assoc (side x) |x|,(side_eq x).1]
    ring
  rw [e,abs_mul,side_abs,one_mul]
  exact a.trans (mul_le_mul_of_nonneg_left scale_info.2.1 (sq_nonneg _))

def Fits (x d B : ℝ) : Prop :=
    |testF (x+d) - testF x - d*testP x - d^2/2*testQ x| ≤ d^2*B ∧
    |testP (x+d) - testP x - d*testQ x| ≤ |d| *B ∧
    |testQ (x+d) - testQ x| ≤ B ∧
    |testG (x+d) - testG x - d*testR x| ≤ |d| *B ∧
    |testR (x+d) - testR x| ≤ B

theorem crosses {x d B : ℝ} (a : |x| ≤ |d|) (b : |x+d| ≤ |d|) (e : 4*scaleM ≤ B) :
    Fits x d B := by
  have c := scale_info.1
  have s : 2*scaleM ≤ B := by linarith
  have u := p_lip x (x+d)
  have v := g_lip x (x+d)
  rw [add_sub_cancel_left] at u v
  have r := r_bound x
  have q := q_bound x
  refine ⟨?_,?_,?_,?_,?_⟩
  · have small (y : ℝ) (le : |y| ≤ |d|) : |testF y - y*testP 0| ≤ d^2*scaleM :=
      (at_origin y).trans (mul_le_mul_of_nonneg_right (sq_le_sq.mpr le) c)
    have w := p_lip 0 x
    rw [sub_zero] at w
    have p : |d * (testP x - testP 0)| ≤ d^2*scaleM := by
      rw [abs_mul]
      have z := mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_right a c)) (abs_nonneg d)
      simpa only [← mul_assoc,← sq,sq_abs] using z
    have t : |d^2/2*testQ x| ≤ d^2/2*scaleM := by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ d^2/2 by positivity)]
      exact mul_le_mul_of_nonneg_left q (by positivity)
    have l := abs_le.mp (small x a)
    have m := abs_le.mp (small (x+d) b)
    have w1 := abs_le.mp p
    have w2 := abs_le.mp t
    apply abs_le.mpr
    constructor <;> linarith only [l.1,l.2,m.1,m.2,w1.1,w1.2,w2.1,w2.2,
      mul_le_mul_of_nonneg_left e (sq_nonneg d),mul_nonneg (sq_nonneg d) c]
  · apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith only [u,mul_le_mul_of_nonneg_left q (abs_nonneg d),mul_le_mul_of_nonneg_left s (abs_nonneg d)]
  · exact (abs_sub _ _).trans ((add_le_add (q_bound _) q).trans (by linarith))
  · apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith only [v,mul_le_mul_of_nonneg_left r (abs_nonneg d),mul_le_mul_of_nonneg_left s (abs_nonneg d)]
  · exact (abs_sub _ _).trans ((add_le_add (r_bound _) r).trans (by linarith))

theorem stays_pos {x d B : ℝ} (a : 0 ≤ x) (b : 0 ≤ x+d) (e : |d| *scaleM ≤ B) :
    Fits x d B := by
  have u := (moments 0 a b).2.2
  have v := (moments 1 a b).2.1
  have q := (moments 2 a b).1
  have w := (moments 3 a b).2.1
  have r := (moments 4 a b).1
  have ab {j : ℕ} (z : M j 0 ≤ scaleM) : |d| *M j 0 ≤ B :=
    (mul_le_mul_of_nonneg_left z (abs_nonneg d)).trans e
  have cd {j : ℕ} (z : M j 0 ≤ scaleM) : d^2*M j 0 ≤ |d| *B := by
    simpa only [← mul_assoc,← sq,sq_abs] using mul_le_mul_of_nonneg_left (ab z) (abs_nonneg d)
  unfold Fits
  simp only [testF,testP,testQ,testG,testR,side,if_pos a,if_pos b,one_mul,abs_of_nonneg a,
    abs_of_nonneg b]
  refine ⟨?_,?_,q.trans (ab scale_info.2.2.1),?_,?_⟩
  · have t := mul_le_mul_of_nonneg_left (ab scale_info.2.2.1) (sq_nonneg d)
    rw [show |d|^3 = d^2 * |d| by rw [pow_succ,sq_abs]] at u
    rw [mul_assoc (d^2) |d|] at u
    convert u.trans t using 1; ring_nf
  · rw [← abs_neg]
    convert v.trans (cd scale_info.2.2.1) using 1; ring_nf
  · convert w.trans (cd scale_info.2.2.2.2) using 1; ring_nf
  · rw [← abs_neg]
    convert r.trans (ab scale_info.2.2.2.2) using 1; ring_nf

theorem stays_neg {x d B : ℝ} (a : x < 0) (b : x+d < 0) (e : |d| *scaleM ≤ B) :
    Fits x d B := by
  have l : 0 ≤ -x := by linarith
  have m : 0 ≤ -x + -d := by linarith
  have h := stays_pos l m (B:=B) (by rwa [abs_neg])
  unfold Fits at h ⊢
  simp only [testF,testP,testQ,testG,testR,side,if_pos l,if_pos m,one_mul,abs_of_nonneg l,
    abs_of_nonneg m,abs_neg d,neg_sq d] at h
  simp only [testF,testP,testQ,testG,testR,side,if_neg (not_le.mpr a),if_neg (not_le.mpr b),
    abs_of_neg a,abs_of_neg b,show -(x+d) = -x + -d by ring]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← abs_neg]
    convert h.1 using 1; ring_nf
  · convert h.2.1 using 1; ring_nf
  · rw [← abs_neg]
    convert h.2.2.1 using 1; ring_nf
  · convert h.2.2.2.1 using 1; ring_nf
  · rw [← abs_neg]
    convert h.2.2.2.2 using 1; ring_nf

theorem fits_all (x d h : ℝ) (e : |d| ≤ h) : Fits x d (4*scaleM*(h + near h x)) := by
  have u := scale_info.1
  have v : 0 ≤ h := (abs_nonneg _).trans e
  have w : 0 ≤ near h x := by unfold near; split <;> norm_num
  have m : |d| *scaleM ≤ 4*scaleM*(h + near h x) := by
    nlinarith [mul_le_mul_of_nonneg_right e u,mul_nonneg u v,mul_nonneg u w]
  have cross (a : |x| ≤ |d|) (b : |x+d| ≤ |d|) : Fits x d (4*scaleM*(h + near h x)) := by
    apply crosses a b
    rw [near,if_pos (a.trans e)]
    nlinarith
  by_cases a : 0 ≤ x
  · by_cases b : 0 ≤ x+d
    · exact stays_pos a b m
    apply cross <;> rw [abs_of_neg (show d < 0 by linarith),abs_le] <;> constructor <;> linarith
  by_cases b : 0 ≤ x+d
  · apply cross <;> rw [abs_of_pos (show 0 < d by linarith),abs_le] <;> constructor <;> linarith
  exact stays_neg (lt_of_not_ge a) (lt_of_not_ge b) m

def gaussianJet : Jet (M 0 0) (4*scaleM) :=
  ⟨testF,testP,testQ,testG,testR,mul_nonneg (by norm_num) scale_info.1,eq_first,eq_second,fits_all⟩

#print axioms gaussianJet
end DelayedInformation.Blocks.Stein

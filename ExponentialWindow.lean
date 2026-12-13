import CentredSharp

/-! An exponential concentration estimate on the unscaled sum.
The bounded increasing test x/(1+|x|) avoids a sum over strips. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks.Stein

def testClip (x : ℝ) := x/(1+|x|)
def smallWeight (x : ℝ) := 1/(1+|x|)^2

theorem clip_cap (x : ℝ) : x * testClip x ≤ |x| := by
  rw [testClip,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [sq_abs x, abs_nonneg x]

theorem clip_lower {x d B : ℝ} (h : |d| ≤ B) :
    d^2 * smallWeight x ≤ (1+B) * (d * (testClip (x+d) - testClip x)) := by
  have den : 1+|x+d| ≤ (1+B)*(1+|x|) := by
    nlinarith [abs_add_le x d,mul_nonneg ((abs_nonneg d).trans h) (abs_nonneg x)]
  have num : d^2 ≤ d*((x+d)*(1+|x|) - x*(1+|x+d|)) := by
    have p : |x*(|x+d|-|x|)| ≤ |d| *|x| := by
      have q := abs_abs_sub_abs_le (x+d) x
      rw [add_sub_cancel_left] at q
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right q (abs_nonneg _)
    have k : d*(x*(|x+d|-|x|)) ≤ |d| * (|d| * |x|) := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left p (abs_nonneg _)
    rw [← mul_assoc |d|,← sq,sq_abs] at k
    linarith only [k]
  have a : 0 < 1+|x| := by positivity
  have b : 0 < 1+|x+d| := by positivity
  have p : 0 < 1+B := by linarith [(abs_nonneg d).trans h]
  unfold testClip smallWeight
  field_simp
  rw [div_le_div_iff₀ (sq_pos_of_pos a) (mul_pos b a)]
  linarith only [mul_le_mul_of_nonneg_left den (mul_nonneg (sq_nonneg d) a.le),
    mul_le_mul_of_nonneg_left num (mul_pos p (sq_pos_of_pos a)).le]

theorem exp_weight {x d B : ℝ} (hd : |d| ≤ B) :
    exp (-|x+d|) ≤ 4*(1+B)^2 * smallWeight x := by
  have u : 1+|x| ≤ (1+B)*(1+|x+d|) := by
    have a := abs_sub (x+d) d
    rw [add_sub_cancel_right] at a
    nlinarith [mul_nonneg ((abs_nonneg d).trans hd) (abs_nonneg (x+d))]
  have a := Real.add_one_le_exp (|x+d|/2)
  have b : 1 + |x| ≤ (1+B)*(2*exp (|x+d|/2)) :=
    u.trans (mul_le_mul_of_nonneg_left (by linarith)
      (by linarith [(abs_nonneg _).trans hd]))
  have k := pow_le_pow_left₀ (by positivity) b 2
  rw [mul_pow,mul_pow,← exp_nat_mul,show (↑(2:ℕ):ℝ) * (|x+d|/2) = |x+d| by push_cast; ring] at k
  rw [exp_neg,smallWeight]
  have p : 0 < 1 + |x| := by positivity
  rw [← one_div,← mul_div_assoc,mul_one,div_le_div_iff₀ (exp_pos _) (sq_pos_of_pos p)]
  linarith only [k]

variable {Ω : Type} [Fintype Ω] (P : Source Ω) (z : Ω → ℝ) {n : ℕ}

theorem exp_small (zero : avg P z = 0) {σ B : ℝ} (hs : 0 < σ) (hb : 0 < B)
    (var : second P z = σ^2) (size : ∀ a, |z a| ≤ B) (hn : 1 ≤ n) :
    avg (iid P n) (fun x => exp (-|sumAt z n x|)) ≤
      (4*(1+B)^3/σ) / √(n:ℝ) := by
  let S := sumAt z n
  let Q := iid P n
  let A := 4*(1+B)^2
  let e := avg Q (fun x => exp (-|S x|))
  have hp : 0 ≤ A := by unfold A; positivity
  have v2 : second Q S = n*σ^2 := by
    have a := (walk_moments P z zero (univ : Finset (Fin n))).2.1
    unfold second at var
    rw [card_univ,Fintype.card_fin,var] at a
    exact a
  have up : avg Q (fun x => S x * testClip (S x)) ≤ √(n:ℝ)*σ := by
    refine (avg_le Q (fun x => clip_cap (S x))).trans ((mean_abs _ _).trans_eq ?_)
    rw [v2,sqrt_mul (Nat.cast_nonneg _),sqrt_sq hs.le]
  have step (i : Fin n) :
      σ^2 * e ≤ (A*(1+B)) * avg Q (fun x => z (x i)*testClip (S x)) := by
    let T := omitAt z i
    have w (x) : S x = T x + z (x i) := (restore z i x).symm
    have k := avg_le Q (fun x => exp_weight (x:=T x) (size (x i)))
    have l := avg_le Q (fun x => clip_lower (x:=T x) (size (x i)))
    have first := resample P i z (fun x => testClip (T x)) (fun x a => by simp only [T,fixed])
    have snd := resample P i (fun a => z a ^ 2) (fun x => smallWeight (T x))
      (fun x a => by simp only [T,fixed])
    unfold second at var
    rw [zero,zero_mul] at first
    rw [var] at snd
    simp only [← w,avg_scale] at k
    simp only [← w,avg_scale,mul_sub,avg_sub] at l
    rw [snd,first,mul_zero,sub_zero] at l
    exact (mul_le_mul_of_nonneg_left k (sq_nonneg σ)).trans (by
      rw [mul_left_comm,mul_assoc A (1+B)]
      exact mul_le_mul_of_nonneg_left l hp)
  have u := sum_le_sum (s:=univ) (fun i _ => step i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at u
  have id : ∑ i, avg Q (fun x => z (x i)*testClip (S x)) = avg Q (fun x => S x*testClip (S x)) := by
    unfold avg
    rw [sum_comm]
    simp_rw [← mul_sum,← sum_mul]
    rfl
  rw [id] at u
  have q := u.trans (mul_le_mul_of_nonneg_left up (by positivity))
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  change e ≤ _
  apply (mul_le_mul_iff_of_pos_left (show 0 < (n:ℝ)*σ^2 by positivity)).mp
  rw [mul_assoc]
  apply q.trans_eq
  unfold A
  field_simp
  linear_combination 4*(1+B)^3*σ^2 * sq_sqrt pn.le

#print axioms exp_small
end DelayedInformation.Blocks.Stein

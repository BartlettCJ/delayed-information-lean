import CriticalProfile

/-! Uniform lower bound over every alphabet. Only the upper bound
needs the logarithm of the alphabet size near its entropy. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks
open Stein

variable {Ω : Type} [Fintype Ω] {P : Source Ω} {t v ε A : ℝ} {m : ℕ}

def centralTerm (t v : ℝ) (m : ℕ) := v + (t-log m)/2 - log 2/2

theorem Central.lower [DecidableEq Ω] (c : Central P t v ε) (hm : 0 < m) :
    centralTerm t v m - ε ≤ loss P id (Fin m) := by
  obtain ⟨w,a,b,e,l⟩ := c.half
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have h := fractional_loss P w (show (0:ℝ) < 1/2 by norm_num) a b e (Fin m)
  rw [selected,Fintype.card_fin,one_div,log_inv] at h
  have r : avg P (fun x => w x * fluct P t x) =
      (∑ x, w x * P.p x * (-log (P.p x))) - (1/2)*t := by
    rw [← e,sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by unfold fluct; ring
  rw [r] at l
  unfold centralTerm
  linarith only [l,h]

theorem Central.window_terms [DecidableEq Ω] (c : Central P t v ε) (hm : 0 < m) (off : |t-log m| ≤ A) :
    (((light P t)ᶜ.card : ℕ):ℝ) ≤ m * (exp A * ε) ∧
    m * (∑ x ∈ light P t, P.p x ^ 2) ≤ exp A * ε := by
  let W := fun x => exp (-|fluct P t x|)
  have p : 0 < (m:ℝ) := by exact_mod_cast hm
  have a := exp_le_exp.mpr (abs_le.mp off).2
  rw [exp_sub,exp_log p,div_le_iff₀ p] at a
  have b := exp_le_exp.mpr (show log m - t ≤ A by linarith [(abs_le.mp off).1])
  rw [exp_sub,exp_log p] at b
  have g := mul_le_mul_of_nonneg_left c.window (exp_pos A).le
  change exp A * avg P W ≤ _ at g
  constructor
  · have u : ∑ x ∈ (light P t)ᶜ, (1:ℝ) ≤ ∑ x, exp t * (P.p x * W x) := by
      refine le_trans (b:=∑ x ∈ (light P t)ᶜ, exp t * (P.p x * W x)) ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
      swap
      · exact fun x _ _ => mul_nonneg (exp_pos _).le (mul_nonneg (P.pos x).le (exp_pos _).le)
      apply sum_le_sum
      intro x h
      have l : fluct P t x ≤ 0 := sub_nonpos.mpr (by simpa [light] using h)
      unfold W
      rw [abs_of_nonpos l,neg_neg,fluct,exp_sub,exp_neg,exp_log (P.pos x)]
      have px := P.pos x
      exact le_of_eq (by field_simp; ring)
    rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at u
    have d := mul_le_mul_of_nonneg_right a (avg_nn P (g:=W) (fun _ => (exp_pos _).le))
    exact u.trans (d.trans (by rw [mul_comm (exp A),mul_assoc]; exact mul_le_mul_of_nonneg_left g p.le))
  · apply le_trans _ g
    unfold avg
    rw [mul_sum,mul_sum]
    refine le_trans (b:=∑ x ∈ light P t, exp A * (P.p x * W x)) ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
    swap
    · exact fun x _ _ => mul_nonneg (exp_pos _).le (mul_nonneg (P.pos x).le (exp_pos _).le)
    apply sum_le_sum
    intro x h
    have l : 0 < fluct P t x := sub_pos.mpr (mem_filter.mp h).2
    unfold W
    rw [abs_of_pos l,fluct,neg_sub,exp_sub,exp_neg,exp_log (P.pos x),div_inv_eq_mul]
    have f := (div_le_iff₀ (exp_pos t)).mp b
    linarith only [mul_le_mul_of_nonneg_right f (sq_nonneg (P.p x))]

theorem collision_estimate {q s u b k : ℝ} (hk : 0 < k) (le : k ≤ b) (near : b-k ≤ b*u)
    (small : u ≤ 1/2) (hq : 1/4 ≤ q) (lq : q ≤ 1) (hs : 0 ≤ s) (cap : b*s ≤ u)
    (one : 1 ≤ k) :
    q * log (b/k + b*(1-1/k)*s/q^2) ≤ 6*u := by
  have bp := hk.trans_le le
  have qp : 0 < q := by linarith
  have up := (mul_nonneg bp.le hs).trans cap
  have diff : b/k-1 ≤ 2*u := by
    have w : b ≤ 2*k := by linarith only [near,mul_le_mul_of_nonneg_left small bp.le]
    rw [sub_le_iff_le_add,div_le_iff₀ hk]
    linarith only [near,mul_le_mul_of_nonneg_right w up]
  have f : 0 ≤ 1-1/k := sub_nonneg.mpr ((div_le_one hk).mpr one)
  have pos : 0 < b/k + b*(1-1/k)*s/q^2 := by positivity
  have e : q * (b*(1-1/k)*s/q^2) ≤ 4*u := by
    rw [← mul_div_assoc,show q^2 = q*q by ring,mul_div_mul_left _ _ qp.ne',div_le_iff₀ qp]
    have a : 1-1/k ≤ 1 := sub_le_self _ (by positivity)
    linarith only [cap,mul_le_mul_of_nonneg_right a (mul_nonneg bp.le hs),
      mul_le_mul_of_nonneg_right hq up]
  have r := mul_le_mul_of_nonneg_left diff qp.le
  have z := mul_le_mul_of_nonneg_right lq up
  linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos pos) qp.le,e,r,z]

theorem Central.upper [DecidableEq Ω] (c : Central P t v ε) (hm : 0 < m)
    (off : |t-log m| ≤ A) (small : exp A * ε ≤ 1/4) :
    loss P id (Fin m) ≤ centralTerm t v m + (4 + A + 6*exp A)*ε := by
  have ep := (abs_nonneg _).trans c.tailProb
  have lo : 1 ≤ exp A := one_le_exp_iff.mpr ((abs_nonneg _).trans off)
  have tiny : ε ≤ 1/4 := (le_mul_of_one_le_left ep lo).trans small
  let q := lightMass P t
  have d : |q-1/2| ≤ ε := c.tailProb
  have ql : 1/4 ≤ q := by linarith [(abs_le.mp d).1]
  have qu : q ≤ 1 := by linarith [(abs_le.mp d).2]
  have qp : 0 < q := by linarith
  let a := (light P t)ᶜ.card
  obtain ⟨he,hc⟩ := c.window_terms hm off
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have lt : (a:ℝ) < m := by
    change (a:ℝ) ≤ _ at he
    linarith only [mp,he,mul_le_mul_of_nonneg_left small mp.le]
  have na : a < m := by exact_mod_cast lt
  have pos : 0 < ((m-a:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt na
  have u : (m:ℝ)-((m-a:ℕ):ℝ) ≤ m*(exp A*ε) := by
    rw [Nat.cast_sub na.le,sub_sub_cancel]
    exact he
  have r := ((lemma4 P t hm qp).2 (Nat.sub_pos_of_lt na)).trans
    (collision_estimate pos (by exact_mod_cast Nat.sub_le m a) u (by linarith) ql qu
      (sum_nonneg fun _ _ => sq_nonneg _) hc (by exact_mod_cast Nat.sub_pos_of_lt na))
  have l : tail P id t = plus P (fluct P t) := by simp only [tail,surprise,id_eq,atom_mass,fluct,plus,avg]
  rw [D,l] at r
  have w : (q-1/2)*(t-log m) ≤ ε*A :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul d off (abs_nonneg _) ep)
  have g := log_le_sub_one_of_pos (show 0 < 2*q by positivity)
  rw [log_mul (by norm_num) qp.ne'] at g
  have s : -(q-1/2)*log 2 ≤ ε := by
    apply (mul_le_mul_of_nonneg_right (show -(q-1/2) ≤ ε by linarith [(abs_le.mp d).1]) log2_pos.le).trans
    have z := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith only [mul_le_mul_of_nonneg_left z ep]
  have z := mul_le_mul_of_nonneg_left (abs_le.mp d).2 qp.le
  unfold centralTerm
  change loss P id (Fin m) - (plus P (fluct P t) + q*(t-log m) + q*log q) ≤ _ at r
  linarith only [r,w,(abs_le.mp c.positivePart).2,s,z,mul_le_mul_of_nonneg_right qu ep,
    mul_le_mul_of_nonneg_left g qp.le]

#print axioms Central.lower
#print axioms Central.upper
end DelayedInformation.Blocks

import Condition

/-! An unnormalised logarithmic score. Its regret is the scalar
relative entropy. All occurrences with a zero second argument have
zero first argument as well. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

def kl (x y : ℝ) := x * (log x - log y) + y - x

theorem root_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x → 0 < y) :
    (√x - √y)^2 ≤ kl x y := by
  rcases hx.eq_or_lt with e|p
  · subst x
    simp [kl, sq_sqrt hy]
  have q := h p
  have a := sqrt_pos_of_pos p
  have b := sqrt_pos_of_pos q
  have le := log_le_sub_one_of_pos (div_pos b a)
  rw [log_div b.ne' a.ne', log_sqrt hy, log_sqrt hx] at le
  have d := mul_le_mul_of_nonneg_left le hx
  rw [mul_sub x _ 1, mul_one, show x * (√y / √x) = √y * √x by
    rw [← mul_div_assoc,div_eq_iff a.ne',mul_assoc,← sq,sq_sqrt hx,mul_comm]] at d
  unfold kl
  nlinarith only [d, sq_sqrt hx, sq_sqrt hy]

theorem root_upper {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    kl x y ≤ 4 * (√x - √y)^2 := by
  have hy := hx.trans h
  rcases hx.eq_or_lt with e|p
  · subst x
    simp [kl,sq_sqrt hy]
    linarith
  have q := p.trans_le h
  have le := log_le_sub_one_of_pos (div_pos p q)
  rw [log_div p.ne' q.ne'] at le
  have lg := mul_le_mul_of_nonneg_left le hx
  rw [mul_sub x _ 1, mul_one, ← mul_div_assoc, le_sub_iff_add_le, le_div_iff₀ q] at lg
  have ss : (√x + √y)^2 ≤ 4*y := by
    nlinarith [sq_nonneg (√x-√y),sq_sqrt hx,sq_sqrt hy]
  have t := mul_le_mul_of_nonneg_left ss (sq_nonneg (√x-√y))
  rw [← mul_pow,mul_comm (√x - √y) (√x + √y),← sq_sub_sq,sq_sqrt hx,sq_sqrt hy] at t
  unfold kl
  apply (mul_le_mul_iff_of_pos_right q).mp
  nlinarith only [lg,t]

variable {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]
variable (P : Source Ω) (m : Ω → A) (b : Ω → B)

omit [Fintype B] in
theorem pred_total (x : Ω) : ∑ u, pred P m b (b x) u = 1 := by
  unfold pred
  rw [← DelayedInformation.sum_div, pair_sum,div_self (mass_here P b x).ne']

/-- Reweight using conditional probabilities, for a test function depending
on the same partition. -/
theorem integrate_pred (g : B → A → ℝ) :
    (∑ x, P.p x * ∑ u, pred P m b (b x) u * g (b x) u) =
      ∑ x, P.p x * g (b x) (m x) := by
  have r := weighted P (m &ₘ b) (fun y => g y.2 y.1)
  simp only [pair] at r
  rw [weighted P b (fun v => ∑ u, pred P m b v u * g v u), r, Fintype.sum_prod_type,
    sum_comm (s := univ (α := A))]
  apply sum_congr rfl
  intro v _
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  dsimp [pred]
  rw [← mul_assoc]
  rcases (mass_nonneg P b v).eq_or_lt with e|lt
  · have le : mass P (m &ₘ b) (u,v) ≤ mass P b v := by
      rw [← pair_sum P m b v]
      exact single_le_sum (fun w _ => mass_nonneg P (m &ₘ b) (w,v)) (mem_univ u)
    have hz := (mass_nonneg P (m &ₘ b) (u,v)).antisymm (le.trans e.ge)
    rw [← hz,zero_div,mul_zero]
  · rw [mul_div_cancel₀ _ lt.ne']

def risk (P : Source Ω) (m : Ω → A) (r : Ω → A → ℝ) :=
  ∑ x, P.p x * (-log (r x (m x)) + (∑ u, r x u) - 1)

theorem bayes_risk :
    risk P m (fun x => pred P m b (b x)) = cond P m b := by
  rw [risk,cond_expand]
  simp only [pred_total,add_sub_cancel_right]

/-- Exact identity for any predictor constant on the conditioning cells. -/
theorem regret (r : Ω → A → ℝ) (flat : ∀ x z, b x = b z → r x = r z) :
    risk P m r - cond P m b =
      ∑ x, P.p x * ∑ u, kl (pred P m b (b x) u) (r x u) := by
  classical
  letI : Nonempty Ω := by
    by_contra he
    haveI := not_nonempty_iff.mp he
    have := P.total
    simp at this
  let g (v : B) (u : A) := log (pred P m b v u) - log (r (Function.invFun b v) u)
  have e (x) : r (Function.invFun b (b x)) = r x := flat _ _ (Function.invFun_eq ⟨x,rfl⟩)
  have a := integrate_pred P m b g
  simp only [g,e] at a
  simp only [risk,cond_expand,kl,sum_sub_distrib,sum_add_distrib,pred_total,
    mul_sub,mul_add,mul_one,mul_neg,sum_neg_distrib]
  simp only [mul_sub,sum_sub_distrib] at a
  linarith

theorem predictor_upper (r : Ω → A → ℝ) (flat : ∀ x z, b x = b z → r x = r z)
    (nn : ∀ x u, 0 ≤ r x u) (hs : ∀ x, 0 < r x (m x)) :
    cond P m b ≤ risk P m r := by
  rw [← sub_nonneg,regret P m b r flat]
  refine sum_nonneg fun x _ => mul_nonneg (P.pos x).le (sum_nonneg fun u _ => ?_)
  apply (sq_nonneg _).trans (root_lower (pred_nn P m b _ _) (nn x u) ?_)
  intro hp
  have hz : (cell (m &ₘ b) (u,b x)).Nonempty := by
    by_contra he
    simp [pred,mass,not_nonempty_iff_eq_empty.mp he] at hp
  obtain ⟨w,hw⟩ := hz
  have hw' := mem_cell.mp hw
  have h1 : m w = u := congrArg Prod.fst hw'
  have h2 : b w = b x := congrArg Prod.snd hw'
  rw [← h1,← flat w x h2]
  exact hs w

end DelayedInformation.Blocks

import Pack

/-! A one-bit-scale comparison between optimal aggregation loss and
the positive part of the information spectrum, at any alphabet size. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]
variable (P : Source Ω) (a : Ω → A)

theorem width_tail : tail P a (log (Fintype.card A)) ≤ 1 := by
  letI : Nonempty Ω := by
    by_contra he
    haveI := not_nonempty_iff.mp he
    have := P.total
    simp at this
  letI : Nonempty A := ⟨a (Classical.arbitrary Ω)⟩
  let m := (Fintype.card A : ℝ)
  have hm : 0 < m := by unfold m; positivity
  have h (p : ℝ) (hp : 0 ≤ p) : p * max (-log p - log m) 0 ≤ m⁻¹ := by
    rcases hp.eq_or_lt with e|pos
    · rw [← e,zero_mul]
      exact (inv_pos.mpr hm).le
    have t := log_le_sub_one_of_pos (div_pos (inv_pos.mpr hm) pos)
    rw [log_div (inv_pos.mpr hm).ne' pos.ne',log_inv] at t
    have l := mul_le_mul_of_nonneg_left t hp
    rw [mul_sub p _ 1,mul_div_cancel₀ _ pos.ne',mul_one] at l
    rw [mul_max_of_nonneg _ _ hp,mul_zero]
    exact max_le (by linarith) (inv_pos.mpr hm).le
  unfold tail surprise
  rw [weighted P a (fun u => max (-log (mass P a u) - log (Fintype.card A)) 0)]
  apply (sum_le_sum (fun u _ => h _ (mass_nonneg P a u))).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_inv_cancel₀ hm.ne').le

theorem packing_lower (B : Type) [Fintype B] [DecidableEq B] [Nonempty B] :
    tail P a (log (Fintype.card B)) ≤ loss P a B + 1 := by
  obtain ⟨g,e⟩ := loss_attained P a B
  rw [e]
  apply le_trans _ (add_le_add le_rfl (width_tail P (g ∘ a)))
  rw [expand,expand,← sum_sub_distrib,tail,tail,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_sub, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (P.pos x).le
  have h := log_le_log (mass_here P a x) (mass_group P a g x)
  let b := log (Fintype.card B)
  have e' : surprise P (g ∘ a) x ≤ surprise P a x := neg_le_neg h
  change max (surprise P a x - b) 0 ≤ surprise P a x - surprise P (g ∘ a) x +
    max (surprise P (g ∘ a) x - b) 0
  exact max_le (by linarith [le_max_left (surprise P (g ∘ a) x - b) 0])
    (add_nonneg (sub_nonneg.mpr e') (le_max_right _ _))

omit [Fintype A] in
theorem tail_shift (x y : ℝ) :
    tail P a x ≤ tail P a y + max (y-x) 0 := by
  unfold tail
  rw [← one_mul (max (y-x) 0),← P.total, sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (max_le
    (by linarith [le_max_left (surprise P a w - y) 0,le_max_left (y-x) 0])
    (add_nonneg (le_max_right _ _) (le_max_right _ _))) (P.pos w).le

theorem loss_width (B : Type) [Fintype B] [DecidableEq B] [Nonempty B] :
    H P a - log (Fintype.card B) ≤ loss P a B := by
  obtain ⟨g,e⟩ := loss_attained P a B
  rw [e]
  exact sub_le_sub_left (entropy_cap P _) _

#print axioms packing_lower
end DelayedInformation.Blocks

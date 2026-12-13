import Budget

/-! A deterministic binning inequality obtained from a minimum of the
sum of squares. No ordering of the input masses is required. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
variable (P : Source Ω) (a : Ω → A)

omit [Fintype A] [Fintype B] in
theorem moved (g : A → B) (u : A) (v w : B) :
    mass P ((Function.update g u v) ∘ a) w =
      mass P (g ∘ a) w + (if v = w then mass P a u else 0) -
      (if g u = w then mass P a u else 0) := by
  simp only [mass,cell,sum_filter,Function.comp_apply,ite_sum_zero,← sum_add_distrib,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : a x = u
  · have hv : Function.update g u v (a x) = v := by rw [h,Function.update_self]
    simp only [hv, if_true, h]
    ring
  · simp [h,Function.update_of_ne h]

omit [Fintype A] in
theorem move_cost (g : A → B) (u : A) (v : B) (ne : g u ≠ v) :
    (∑ w, mass P ((Function.update g u v) ∘ a) w ^ 2) =
      (∑ w, mass P (g ∘ a) w ^ 2) +
        (2 * mass P (g ∘ a) v * mass P a u + mass P a u ^ 2) +
        (mass P a u ^ 2 - 2 * mass P (g ∘ a) (g u) * mass P a u) := by
  let p := mass P a u
  let b := mass P (g ∘ a)
  have step (w : B) : mass P ((Function.update g u v) ∘ a) w ^ 2 =
      b w ^ 2 + (if v = w then 2*b w*p + p^2 else 0) +
        (if g u = w then p^2 - 2*b w*p else 0) := by
    rw [moved]
    dsimp [p,b]
    split_ifs with h e
    · exact (ne (e.trans h.symm)).elim
    all_goals ring
  simp_rw [step]
  simp only [sum_add_distrib,Fintype.sum_ite_eq]
  rfl

/-- For every observed label the other mass sharing its bin is at most
the reciprocal of the alphabet cardinality. -/
theorem packed (B : Type) [Fintype B] [DecidableEq B] [Nonempty B] :
    ∃ g : A → B, ∀ x, mass P (g ∘ a) (g (a x)) ≤ mass P a (a x) + (Fintype.card B : ℝ)⁻¹ := by
  obtain ⟨g,_,opt⟩ := exists_min_image univ
    (fun g : A → B => ∑ w, mass P (g ∘ a) w ^ 2) univ_nonempty
  let b := mass P (g ∘ a)
  obtain ⟨v,_,minv⟩ := exists_min_image univ b univ_nonempty
  have small : b v ≤ (Fintype.card B : ℝ)⁻¹ := by
    have t := (sum_le_sum (s := univ) (fun w hw => minv w hw)).trans_eq (mass_total P (g ∘ a))
    rw [sum_const,card_univ,nsmul_eq_mul] at t
    rw [← one_div, le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card B),mul_comm]
    exact t
  refine ⟨g,fun x => ?_⟩
  have pos := mass_here P a x
  by_cases e : g (a x) = v
  · rw [e]
    exact small.trans (le_add_of_nonneg_left pos.le)
  have h := opt (Function.update g (a x) v) (mem_univ _)
  rw [move_cost P a g (a x) v e] at h
  apply le_trans _ (add_le_add le_rfl small)
  apply (mul_le_mul_iff_of_pos_right pos).mp
  unfold b
  linarith only [h]

def surprise (x : Ω) := -log (mass P a (a x))
def tail (b : ℝ) := ∑ x, P.p x * max (surprise P a x - b) 0

omit [Fintype A] [Fintype B] in
theorem mass_group (g : A → B) (x : Ω) :
    mass P a (a x) ≤ mass P (g ∘ a) (g (a x)) :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ he => mem_cell.mpr (congrArg g (mem_cell.mp he))) (fun w _ _ => (P.pos w).le)

theorem loss_map (g : A → B) : loss P a B ≤ H P a - H P (g ∘ a) :=
  sub_le_sub_left (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self g)) _

theorem packing_upper (B : Type) [Fintype B] [DecidableEq B] [Nonempty B] :
    loss P a B ≤ tail P a (log (Fintype.card B)) + log 2 := by
  obtain ⟨g,hg⟩ := packed P a B
  apply (loss_map P a g).trans
  rw [expand,expand,← sum_sub_distrib,tail,← one_mul (log 2),← P.total,
    sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_sub,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (P.pos x).le
  let p := mass P a (a x)
  let q := (Fintype.card B : ℝ)⁻¹
  have hp : 0 < p := mass_here P a x
  have hq : 0 < q := by unfold q; positivity
  have hb : 0 < mass P (g ∘ a) (g (a x)) := mass_here P (g ∘ a) x
  have lq : log q = -log (Fintype.card B) := log_inv _
  have e := hg x
  change mass P (g ∘ a) (g (a x)) ≤ p + q at e
  change -log p - -log (mass P (g ∘ a) (g (a x))) ≤ max (-log p - log (Fintype.card B)) 0 + log 2
  rcases le_total q p with h|h
  · have l := log_le_log hb (e.trans (by linarith : p+q ≤ 2*p))
    rw [log_mul (by norm_num) hp.ne'] at l
    linarith only [l, le_max_right (-log p - log (Fintype.card B)) 0]
  · have l := log_le_log hb (e.trans (by linarith : p+q ≤ 2*q))
    rw [log_mul (by norm_num) hq.ne'] at l
    linarith only [l,lq, le_max_left (-log p - log (Fintype.card B)) 0]

#print axioms packing_upper
end DelayedInformation.Blocks

import IndexLemma

/-! Conditional information at a point. The two one-sided tail
estimates cost one nat each and allow unused alphabet symbols. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω A B D E : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable (P : Source Ω) (a : Ω → A) (b : Ω → B) (d : Ω → D)

def ci (x : Ω) := -log (pred P a b (b x) (a x))

theorem ci_avg : avg P (ci P a b) = cond P a b := (cond_expand P a b).symm

omit [Fintype B] in
theorem ci_pos (x : Ω) : 0 ≤ ci P a b x := by
  have le := (single_le_sum (f:=pred P a b (b x))
    (fun u _ => pred_nn P a b _ u) (mem_univ (a x))).trans (pred_sum P a b _)
  exact neg_nonneg.mpr (log_nonpos (pred_pos P a b x).le le)

omit [Fintype A] [Fintype B] in
theorem ci_eq (x : Ω) : ci P a b x = surprise P (a &ₘ b) x - surprise P b x := by
  unfold ci pred surprise
  erw [log_div (mass_here P (a &ₘ b) x).ne' (mass_here P b x).ne']
  simp only [pair]; ring

omit [Fintype A] [Fintype B] in
theorem surprise_same (eq : ∀ x y, a x = a y ↔ b x = b y) (x : Ω) :
    surprise P a x = surprise P b x := by
  have e : cell a (a x) = cell b (b x) := by ext y; simp [eq]
  unfold surprise mass
  rw [e]

omit [Fintype A] [Fintype B] [Fintype E] in
theorem ci_same (u : Ω → E) (eq : ∀ x y, b x = b y ↔ u x = u y) (x : Ω) :
    ci P a b x = ci P a u x := by
  rw [ci_eq,ci_eq,surprise_same P b u eq]
  exact congrArg (· - surprise P u x) (surprise_same _ _ _ (by simp [pair,eq]) x)

omit [Fintype A] [Fintype B] [Fintype D] in
theorem ci_chain (x : Ω) (h : ∀ v w, b v = b w → d v = d w → a v = a w) :
    ci P b d x = ci P a d x + ci P b (a &ₘ d) x := by
  have e : surprise P (b &ₘ a &ₘ d) x = surprise P (b &ₘ d) x := by
    apply surprise_same
    intro v w
    simp only [pair,Prod.mk.injEq]
    exact ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,h _ _ e.1 e.2,e.2⟩⟩
  rw [ci_eq,ci_eq,ci_eq,e]
  ring

theorem ci_tail (q : B → A → ℝ) (nn : ∀ v u, 0 ≤ q v u)
    (norm : ∀ v, ∑ u, q v u ≤ 1) (pos : ∀ x, 0 < q (b x) (a x)) :
    plus P (fun x => ci P a b x + log (q (b x) (a x))) ≤ 1 := by
  let g := fun t : A × B => q t.2 t.1 * mass P b t.2 / mass P (a &ₘ b) t
  have hg : (∑ x, P.p x * g ((a &ₘ b) x)) ≤ 1 := by
    rw [weighted, Fintype.sum_prod_type, sum_comm, ← mass_total P b]
    apply sum_le_sum
    intro v _
    calc
      _ ≤ ∑ u, q v u * mass P b v := by
        apply sum_le_sum
        intro u _
        dsimp [g]
        rcases (mass_nonneg P (a &ₘ b) (u,v)).eq_or_lt with e|hp
        · rw [← e,zero_mul]
          exact mul_nonneg (nn v u) (mass_nonneg P _ _)
        · rw [mul_div_cancel₀ _ hp.ne']
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (mass_nonneg P _ _) (norm v)
  refine le_trans (avg_le P (g:=fun x => g ((a &ₘ b) x)) ?_) hg
  intro x
  have h := log_le_sub_one_of_pos (div_pos (pos x) (pred_pos P a b x))
  rw [log_div (pos x).ne' (pred_pos P a b x).ne'] at h
  have e : q (b x) (a x) / pred P a b (b x) (a x) = g ((a &ₘ b) x) :=
    div_div_eq_mul_div _ _ _
  change max (-log (pred P a b (b x) (a x)) + log (q (b x) (a x))) 0 ≤ g ((a &ₘ b) x)
  rw [← e]
  exact max_le (by linarith only [h]) (div_pos (pos x) (pred_pos P a b x)).le

omit [Fintype B] in
theorem refinement_tail (f : D → B) (he : ∀ x, f (d x) = b x) :
    plus P (fun x => ci P a d x - ci P a b x) ≤ 1 := by
  have u := ci_tail P a d (fun v => pred P a b (f v)) (fun _ => pred_nn _ _ _ _)
    (fun _ => pred_sum _ _ _ _) (fun x => by dsimp only; rw [he]; exact pred_pos P a b x)
  simpa only [he,ci,sub_neg_eq_add] using u

theorem width_cond_tail [Nonempty A] :
    plus P (fun x => ci P a b x - log (Fintype.card A)) ≤ 1 := by
  have u := ci_tail P a b (fun _ _ => (Fintype.card A:ℝ)⁻¹)
    (fun _ _ => by positivity) (fun _ => by simp [mul_inv_cancel₀ (by positivity : (Fintype.card A:ℝ) ≠ 0)])
    (fun _ => by positivity)
  simpa only [log_inv,sub_eq_add_neg] using u

#print axioms refinement_tail
#print axioms width_cond_tail
end DelayedInformation.Blocks

import Market

/-! A bijection of supported worlds that preserves probabilities and
all arrival and port fibres preserves the entire set of joint costs. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {W W' A A' D D' : Type} [Fintype W] [Fintype W']
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    (P : Source W) (P' : Source W') (e : W ≃ W') (eq : ∀ w, P.p w = P'.p (e w))

include eq in
theorem transport_H (x : W → A) (y : W' → A') (h : ∀ u v, x u = x v ↔ y (e u) = y (e v)) :
    H P x = H P' y := by
  rw [sameH P x (y ∘ e) h]
  apply sum_congr rfl
  intro i _
  apply congrArg negMulLog
  unfold mass cell
  rw [sum_filter,sum_filter]
  exact Fintype.sum_equiv e _ _ (fun w => by simp [eq])

omit [Fintype A'] in
theorem transport_reach (f : W' → A') : reach (f ∘ e) = reach f := by
  classical
  unfold reach
  rw [← image_image]
  have h : univ.image e = univ := by
    ext w
    exact iff_of_true (mem_image.mpr ⟨e.symm w,mem_univ _,e.apply_symm_apply w⟩) (mem_univ _)
  rw [h]

variable (a : ℕ → W → A) (d : ℕ → W → D) (a' : ℕ → W' → A') (d' : ℕ → W' → D')
    (T : ℕ) (c h κ B : ℕ → ℝ) (ceil : Bool)

def allCosts : Set ℝ :=
  {z | ∃ (Z : ℕ → Type) (_ : ∀ t, Fintype (Z t)) (_ : ∀ t, DecidableEq (Z t))
     (S : ∀ t, W → Z t), legalBank a d S T B ∧ machineCost P a d S T c h κ ceil = z}

variable (inEq : ∀ t u v, a t u = a t v ↔ a' t (e u) = a' t (e v))
    (outEq : ∀ t u v, d t u = d t v ↔ d' t (e u) = d' t (e v))

include eq inEq outEq

theorem pull_costs : allCosts P' a' d' T c h κ B ceil ⊆ allCosts P a d T c h κ B ceil := by
  rintro _ ⟨Z,_,_,S,⟨l,r,run,fit⟩,rfl⟩
  refine ⟨Z,inferInstance,inferInstance,fun t => S t ∘ e,
    ⟨fun u v => l (e u) (e v),fun u v => r (e u) (e v),?_,?_⟩,?_⟩
  · exact fun t ht u v q i j => run t ht _ _ q ((inEq t u v).mp i) ((outEq t u v).mp j)
  · intro t ht
    rw [transport_reach]
    exact fit t ht
  apply sum_congr rfl
  intro t _
  simp only [eventLoss,cond,rent,transport_reach]
  have k (t) := transport_H P P' e eq (S t ∘ e) (S t) (fun _ _ => Iff.rfl)
  rw [k,transport_H P P' e eq _ (((S t &ₘ a' t) &ₘ S (t+1) &ₘ d' t)) (by
        simp only [pair,Prod.mk.injEq,Function.comp_apply,inEq,outEq]; intros; trivial),
    transport_H P P' e eq _ (S (t+1) &ₘ d' t) (by
        simp only [pair,Prod.mk.injEq,Function.comp_apply,outEq]; intros; trivial)]

theorem same_costs : allCosts P' a' d' T c h κ B ceil = allCosts P a d T c h κ B ceil := by
  apply Set.Subset.antisymm (pull_costs P P' e eq a d a' d' T c h κ B ceil inEq outEq)
  refine pull_costs P' P e.symm ?_ a' d' a d T c h κ B ceil ?_ ?_
  · intro u; simpa using (eq (e.symm u)).symm
  · intro t u v; simpa using (inEq t (e.symm u) (e.symm v)).symm
  intro t u v; simpa using (outEq t (e.symm u) (e.symm v)).symm

#print axioms same_costs
end DelayedInformation.Blocks

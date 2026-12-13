import InformationTail

/-! Live and residual deficits at any real target. The second bound
works for a whole tuple of stored indices and discarded quotients. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω X M J U Y D : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
    [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]
    [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype D] [DecidableEq D]

def deviation (P : Source Ω) (g : Ω → ℝ) (t : ℝ) :=
  √(second P (fun z => t - g z))

theorem centered_lower (P : Source Ω) (g : Ω → ℝ) {t : ℝ} (e : avg P g = t) :
    plus P (fun z => t - g z) ≤ deviation P g t / 2 :=
  half_sd P _ (by rw [avg_sub,avg_const,e,sub_self])

variable (P : Source Ω) (x : Ω → X) (d : Ω → D) (m : Ω → M)
    (j : Ω → J) (y : Ω → Y) (u : Ω → U)

theorem live_excess [Nonempty M] (hm : ∀ a b, x a = x b → d a = d b → m a = m b)
    {b : ℝ} (budget : b + log (Fintype.card M) ≤ cond P x d) :
    plus P (fun z => b - ci P x (m &ₘ d) z) ≤
      deviation P (ci P x d) (cond P x d) / 2 + 1 := by
  have a := centered_lower P _ (ci_avg P x d)
  have c := width_cond_tail P m d
  apply le_trans _ (add_le_add a c)
  unfold plus
  rw [← avg_add]
  apply avg_le
  intro z
  dsimp only
  apply max_le
  · linarith only [ci_chain P m x d z hm,budget,
      le_max_left (cond P x d - ci P x d z) (0:ℝ),
      le_max_left (ci P m d z - log (Fintype.card M)) (0:ℝ)]
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

def residualInfo (z : Ω) := ci P x (y &ₘ d) z - ci P x (u &ₘ y) z

omit [Fintype U] in
theorem residual_excess
    (hm : ∀ a b, x a = x b → d a = d b → m a = m b)
    (hj : ∀ a b, x a = x b → d a = d b → j a = j b)
    (hu : ∀ a b, m a = m b → j a = j b → d a = d b → u a = u b)
    {k b : ℝ} (budget : b ≤ k) :
    plus P (fun z => b - ci P m (y &ₘ d) z) ≤
      |k - avg P (residualInfo P x d y u)| + deviation P (residualInfo P x d y u) (avg P (residualInfo P x d y u)) / 2 + H P j + 1 := by
  let D := j &ₘ m &ₘ y &ₘ d
  letI : Nonempty Ω := by
    by_contra h
    haveI := not_nonempty_iff.mp h
    have e := P.total
    simp at e
  let F := fun v => (u &ₘ y) (Function.invFun D v)
  have eq (z : Ω) : F (D z) = (u &ₘ y) z := by
    have a : D (Function.invFun D (D z)) = D z := Function.invFun_eq ⟨z,rfl⟩
    simp only [D,pair,Prod.mk.injEq] at a
    exact Prod.ext (hu _ _ a.2.1 a.1 a.2.2.2) a.2.2.1
  let r := residualInfo P x d y u
  let t := avg P r
  have h₁ := centered_lower P r (t:=t) rfl
  have h₂ : avg P (ci P j (m &ₘ y &ₘ d)) ≤ H P j := (ci_avg _ _ _).le.trans (cond_le _ _ _)
  have h₃ := refinement_tail P x (u &ₘ y) D F eq
  apply le_trans _ (add_le_add (add_le_add (add_le_add (le_refl |k-t|) h₁) h₂) h₃)
  unfold plus
  rw [← avg_const P |k-t|,← avg_add,← avg_add,← avg_add]
  apply avg_le
  intro z
  have l := ci_chain P m x (y &ₘ d) z (fun a b h e => hm a b h (congrArg Prod.snd e))
  have s := ci_chain P j x (m &ₘ y &ₘ d) z
    (fun a b h e => hj a b h (congrArg (fun v => v.2.2) e))
  have q : r z = ci P x (y &ₘ d) z - ci P x (u &ₘ y) z := rfl
  have w : ci P x (j &ₘ m &ₘ y &ₘ d) z = ci P x D z := rfl
  dsimp only
  apply max_le
  · linarith only [budget,l,s,q,w,le_abs_self (k-t),
      le_max_left (t-r z) (0:ℝ),le_max_left (ci P x D z - ci P x (u &ₘ y) z) (0:ℝ)]
  · exact add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (le_max_right _ _))
      (ci_pos _ _ _ _)) (le_max_right _ _)

#print axioms live_excess
#print axioms residual_excess
end DelayedInformation.Blocks

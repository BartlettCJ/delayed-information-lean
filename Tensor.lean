import Refinement

/-! Tensorisation by successively exposing full input coordinates.
The coefficient depends on the one-coordinate graph and law alone. -/
noncomputable section
open Finset
namespace DelayedInformation.Blocks

variable {I Ω S M A B C : Type} [DecidableEq I] [Fintype Ω] [Fintype S]
variable {W : Source Ω} {P : Source S}
variable (X : I → Coordinate W P)

def view (s : Finset I) (a : S → A) (w : Ω) (i : I) : S ⊕ A :=
  if i ∈ s then Sum.inl ((X i).read w) else Sum.inr (a ((X i).read w))

def rest (s : Finset I) (a : S → A) (k : I) (w : Ω) (i : I) : Option (S ⊕ A) :=
  if i = k then none else some (view X s a w i)

theorem rest_eq (s : Finset I) (a : S → A) (k : I) (w z : Ω) :
    rest X s a k w = rest X s a k z ↔
      ∀ i, i ≠ k → view X s a w i = view X s a z i := by
  constructor
  · intro e i hi
    simpa [rest,hi] using congrFun e i
  · intro h
    funext i
    by_cases e : i = k
    · simp [rest,e]
    · simp [rest,e,h i e]

theorem rest_refines (s : Finset I) (a : S → A) (c : S → C) (k : I)
    (refines : ∀ x z, a x = a z → c x = c z) (w z : Ω)
    (h : rest X s a k w = rest X s a k z) : rest X s c k w = rest X s c k z := by
  rw [rest_eq] at h ⊢
  intro i hi
  have u := h i hi
  by_cases e : i ∈ s
  · simpa [view,e] using u
  · simp only [view, if_neg e, Sum.inr.injEq] at u ⊢
    exact refines _ _ u

theorem rest_fix (s : Finset I) (a : S → A) (k : I)
    (off : ∀ i j, i ≠ j → ∀ w v, (X i).read ((X j).put w v) = (X i).read w)
    (w : Ω) (v : S) : rest X s a k ((X k).put w v) = rest X s a k w := by
  rw [rest_eq]
  exact fun i hi => by simp [view,off i k hi]

variable [Fintype I] [DecidableEq S] [Fintype M] [DecidableEq M] (m : Ω → M)
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

theorem before_step (s : Finset I) (a : S → A) (k : I) (hk : k ∉ s) :
    cond W m (view X s a) = cond W m (finer (X k) (rest X s a k) a) := by
  apply cond_equiv
  intro w z
  simp only [finer,pair,Prod.mk.injEq,Function.comp_apply,rest_eq]
  constructor
  · intro h
    exact ⟨by simpa [view,hk] using congrFun h k, fun i _ => congrFun h i⟩
  · intro h
    funext i
    by_cases e : i = k
    · subst i
      simp [view,hk,h.1]
    · exact h.2 i e

theorem after_step (s : Finset I) (a : S → A) (k : I) :
    cond W m (view X (insert k s) a) = cond W m (full (X k) (rest X s a k)) := by
  apply cond_equiv
  intro w z
  simp only [full,pair,Prod.mk.injEq,rest_eq]
  constructor
  · intro h
    exact ⟨by simpa [view] using congrFun h k, fun i hi => by simpa [view,hi] using congrFun h i⟩
  · intro h
    funext i
    by_cases e : i = k
    · subst i
      simp [view,h.1]
    · simpa [view,e] using h.2 i e

theorem final_step (a : S → A) (inj : ∀ w z, (∀ i, (X i).read w = (X i).read z) → w = z) :
    cond W m (view X univ a) = 0 := by
  apply cond_of_function
  exact fun w z e => congrArg m (inj w z (fun i => by simpa [view] using congrFun e i))

theorem first_step (a : S → A) :
    cond W m (view X ∅ a) = cond W m (fun w i => a ((X i).read w)) := by
  apply cond_equiv
  simp [funext_iff,view]

variable [Nonempty S]
theorem tensor (a : S → A) (b : S → B) (c : S → C)
    (ac : ∀ x z, a x = a z → c x = c z) (bc : ∀ x z, b x = b z → c x = c z)
    (off : ∀ i j, i ≠ j → ∀ w v, (X i).read ((X j).put w v) = (X i).read w)
    (inj : ∀ w z, (∀ i, (X i).read w = (X i).read z) → w = z)
    {K : ℝ} (pos : 0 < K) (ctl : GraphControl P a b c K) :
    cond W m (fun w i => c ((X i).read w)) ≤
      K * (cond W m (fun w i => a ((X i).read w)) + cond W m (fun w i => b ((X i).read w))) := by
  have bound (s : Finset I) :
      cond W m (view X ∅ c) - cond W m (view X s c) ≤
      K * ((cond W m (view X ∅ a) - cond W m (view X s a)) +
           (cond W m (view X ∅ b) - cond W m (view X s b))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      have step : cond W m (view X s c) - cond W m (view X (insert k s) c) ≤ K *
          ((cond W m (view X s a) - cond W m (view X (insert k s) a)) +
           (cond W m (view X s b) - cond W m (view X (insert k s) b))) := by
        rw [before_step _ _ _ c k hk,after_step,before_step _ _ _ a k hk,after_step,
          before_step _ _ _ b k hk,after_step]
        have fc := rest_fix X s c k off
        exact (local_bound (X k) m _ a b c ctl fc).trans
          (mul_le_mul_of_nonneg_left (add_le_add
            (refine_excess (X k) m _ _ a fc (rest_fix X s a k off) (rest_refines X s a c k ac))
            (refine_excess (X k) m _ _ b fc (rest_fix X s b k off) (rest_refines X s b c k bc))) pos.le)
      linarith only [ih,step]
  have h := bound univ
  simpa only [first_step,final_step X m c inj,final_step X m a inj,final_step X m b inj,
    sub_zero] using h

#print axioms tensor
end DelayedInformation.Blocks

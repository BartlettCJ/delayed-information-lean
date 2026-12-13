import Letter

/-! Information in a possibly randomised block message has an exact-rate
single-letter witness, with at least the average output information. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω X Y W M : Type} [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype W] [Fintype M] [DecidableEq M]
    {P : Source Ω} {R : Source W} {n : ℕ} (C : Coordinate R (iid P n))
    (pp : ∀ u a b, C.put (C.put u a) b = C.put u b)
    (x : Ω → X) (y : Ω → Y) (g : W → M)

include pp in
omit [Fintype X] [DecidableEq X] in
theorem block_channel (read : ∀ u v w, repeatMap x n v = repeatMap x n w →
    g (C.put u v) = g (C.put u w)) :
    ∃ p ∈ channels P x y, n*p.1 = H R g - cond R g C.read ∧
      H R g - cond R g (repeatMap y n ∘ C.read) ≤ n*p.2 := by
  let d := fun s => cond R g (seen (sampleView C) s id)
  let e := fun s => cond R g (seen (sampleView C) s y)
  have zero : (0,0) ∈ channels P x y :=
    ⟨Unit,inferInstance,_,code_ok (fun _ => ()),fun _ _ _ => rfl,code_zero P y ()⟩
  have step (s : Finset (Fin n)) : ∃ p ∈ convexHull ℝ (channels P x y),
      s.card * p.1 = d ∅ - d s ∧ e ∅ - e s ≤ s.card * p.2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,subset_convexHull ℝ _ zero,by simp⟩
    | @insert k s hk ih =>
      obtain ⟨w,hw,a,b⟩ := ih
      obtain ⟨q,hq,r,v⟩ := sample_step C pp x y g read s k hk
      obtain ⟨u,hu,c,l⟩ := hull_add hw hq s.card
      rw [card_insert_of_not_mem hk,Nat.cast_add,Nat.cast_one]
      refine ⟨u,hu,?_,?_⟩
      · rw [c,← r,a]
        unfold d
        ring
      rw [l]
      apply le_trans _ (add_le_add b v)
      unfold e
      exact le_of_eq (by ring)
  have first {A : Type} [Fintype A] [DecidableEq A] (a : Ω → A) :
      cond R g (seen (sampleView C) ∅ a) = H R g := by
    rw [← cond_const R g ()]
    apply cond_equiv
    simp [seen_eq]
  have full : d univ = cond R g C.read := by
    apply cond_equiv
    simp [seen,sampleView,funext_iff]
  have last : e univ = cond R g (repeatMap y n ∘ C.read) := by
    apply cond_equiv
    simp [seen,sampleView,repeatMap,funext_iff]
  obtain ⟨p,hp,a,b⟩ := step univ
  rw [full,card_univ,Fintype.card_fin] at a
  rw [last,card_univ,Fintype.card_fin] at b
  unfold d at a
  unfold e at b
  rw [first] at a b
  rw [(channels_convex P x y).convexHull_eq] at hp
  exact ⟨p,hp,a,b⟩

#print axioms block_channel
end DelayedInformation.Blocks

import Converse

/-! Restrict every kernel to its accessible input. A hidden coordinate
can carry observation noise. Column thinning preserves every row equality. -/
noncomputable section
open Finset
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
variable {X V : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (V i)]
variable (P : Source (∀ i, X i)) (f : (∀ i, X i) → Y) (R : Access X)

theorem trim_blind (K : Family X V) (hk : legal K) (b : blind R K) (i : ι) :
    ∃ L : Family X V, legal L ∧ blind R L ∧ pt P f (together L) = pt P f (together K) ∧
      small (L i) (Fintype.card (X i) + 2) ∧ ∀ j, j ≠ i → L j = K j := by
  classical
  let a : V i → X i ⊕ Bool → ℝ := fun v d => match d with
    | .inl x => K i x v
    | .inr true => slice K i (costCol P) v
    | .inr false => slice K i (resCol P f) v
  obtain ⟨w,hw,sz,hm⟩ := thin a
  let L := scaleAt K i w
  have li (x : X i) (v : V i) : L i x v = w v * K i x v := by simp [L,scaleAt]
  have lj (j : ι) (ne : j ≠ i) : L j = K j := by
    funext x v
    simp [L,scaleAt,Function.update_of_ne ne]
  refine ⟨L,?_,?_,?_,?_,lj⟩
  · intro j
    by_cases he : j = i
    · subst j
      intro x
      constructor
      · exact fun v => by rw [li]; exact mul_nonneg (hw v) ((hk i x).1 v)
      · simp_rw [li]
        exact (hm (.inl x)).trans (hk i x).2
    · rw [lj j he]
      exact hk j
  · intro j x z e
    funext v
    simp only [L,scaleAt,b j x z e]
  · unfold pt value
    rw [cost_cols, cost_cols, res_cols, res_cols]
    exact Prod.ext (scale_col K i w _ (homogeneous_cost P) (hm (.inr true)))
      (congrArg (fun r => H P f - r)
        (scale_col K i w _ (homogeneous_res P f) (hm (.inr false))))
  · refine ⟨active w, by simpa using sz, fun v ne x => ?_⟩
    have wz := (hw v).eq_or_lt.resolve_right (fun hp => ne (mem_filter.mpr ⟨mem_univ _,hp⟩))
    rw [li, ← wz, zero_mul]

theorem reduce_blind (K : Family X V) (hk : legal K) (b : blind R K) (s : Finset ι) :
    ∃ L : Family X V, legal L ∧ blind R L ∧ pt P f (together L) = pt P f (together K) ∧
      ∀ i ∈ s, small (L i) (Fintype.card (X i) + 2) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨K,hk,b,rfl,by simp⟩
  | @insert i s ne ih =>
    obtain ⟨M,hm,bm,e,sm⟩ := ih
    obtain ⟨L,hl,bl,u,si,rest⟩ := trim_blind P f R M hm bm i
    refine ⟨L,hl,bl,u.trans e,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|h
    · exact si
    · rw [rest _ (fun hji => ne (hji ▸ h))]
      exact sm j h


theorem blind_compact (Q : ∀ i, Source (X i)) : IsCompact (allowed Q f R) := by
  classical
  let a := (independent Q)
  let good := {K : Family X (Cap X) | legal K ∧ blind R K}
  have compact : IsCompact good := by
    have h : IsClosed {K : Family X (Cap X) | blind R K} := by
      simp only [blind,Set.setOf_forall]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
    exact compact_legal.inter_right h
  have eq : allowed Q f R = (fun K : Family X (Cap X) => pt a f (together K)) '' good := by
    ext p
    constructor
    · rintro ⟨U,fin,K,hk,b,rfl⟩
      obtain ⟨L,hl,bl,e,sm⟩ := reduce_blind a f R K hk b univ
      have red (i : ι) : ∃ m : X i → Cap X i → ℝ, Nonempty (Recode (L i) m) := by
        apply recode_exists
        simpa [Cap] using sm i (mem_univ _)
      choose M hm using red
      let r := fun i => Classical.choice (hm i)
      refine ⟨M,⟨fun i => (r i).stoch (hl i),?_⟩,(recode_pt a f (recodeProduct r)).symm.trans e⟩
      intro i x z h
      funext w
      by_cases t : ∃ v ∈ (r i).s, (r i).e v = w
      · obtain ⟨v,hv,rfl⟩ := t
        rw [(r i).keep _ hv,(r i).keep _ hv,bl _ _ _ h]
      · push_neg at t
        rw [(r i).new w t,(r i).new w t]
    · rintro ⟨K,⟨hk,b⟩,rfl⟩
      exact ⟨_,inferInstance,K,hk,b,rfl⟩
  rw [eq]
  apply compact.image
  unfold pt rate value residual H DelayedInformation.joint out together
  fun_prop

#print axioms blind_compact
end DelayedInformation.Blocks

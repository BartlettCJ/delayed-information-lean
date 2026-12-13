import Auxiliary
import PrivateNoise

/-! Reduce an auxiliary using one mass constraint per visible letter
and two homogeneous entropy columns. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (P : Source Ω) (x : Ω → X) (y : Ω → Y)

abbrev OutputCap (X : Type) [Fintype X] := Fin (Fintype.card X + 2)

theorem visible_cap {V : Type} [Fintype V] (K : Ω → V → ℝ) (hk : Stoch K)
    (read : ∀ u v, x u = x v → K u = K v) :
    ∃ M : Ω → OutputCap X → ℝ, Stoch M ∧
      (∀ u v, x u = x v → M u = M v) ∧ pt P y M = pt P y K := by
  classical
  let row := fun z => if h : ∃ w, x w = z then K h.choose else fun _ => 0
  have at_x (u) : row (x u) = K u := by
    unfold row
    split
    · rename_i h; exact read _ _ h.choose_spec
    · rename_i h; exact (h ⟨u,rfl⟩).elim
  let a : V → X ⊕ Bool → ℝ := fun v d => match d with
    | .inl z => row z v
    | .inr true => costCol P (fun u => K u v)
    | .inr false => resCol P y (fun u => K u v)
  obtain ⟨w,hw,sz,hm⟩ := thin a
  let L := fun u v => w v * K u v
  have hl : Stoch L := by
    intro u
    refine ⟨fun v => mul_nonneg (hw v) ((hk u).1 v),?_⟩
    have e := hm (.inl (x u))
    simp only [a,at_x] at e
    exact e.trans (hk u).2
  have sm : small L (Fintype.card (OutputCap X)) := by
    refine ⟨active w,by simpa [OutputCap] using sz,fun v ne u => ?_⟩
    have eq := (hw v).eq_or_lt.resolve_right (fun hp => ne (mem_filter.mpr ⟨mem_univ _,hp⟩))
    simp [L,← eq]
  obtain ⟨M,⟨r⟩⟩ := recode_exists sm
  refine ⟨M,r.stoch hl,?_,?_⟩
  · intro u v e
    funext z
    by_cases t : ∃ j ∈ r.s, r.e j = z
    · obtain ⟨j,hj,rfl⟩ := t
      rw [r.keep _ hj,r.keep _ hj]
      simp [L,read u v e]
    push_neg at t
    rw [r.new z t,r.new z t]
  rw [← recode_pt P y r]
  unfold pt value
  rw [cost_cols,cost_cols,res_cols,res_cols]
  have f (C : (Ω → ℝ) → ℝ) (hc : degreeOne C) :
      columns C L = ∑ v, w v * C (fun u => K u v) :=
    sum_congr rfl fun v _ => hc _ _
  rw [f _ (homogeneous_cost P),f _ (homogeneous_res P y)]
  exact Prod.ext (hm (.inr true)) (congrArg (fun z => H P y - z) (hm (.inr false)))

theorem channels_compact : IsCompact (channels P x y) := by
  let good := {K : Ω → OutputCap X → ℝ | Stoch K ∧ ∀ u v, x u = x v → K u = K v}
  have closed : IsClosed good := by
    simp only [good,Stoch,Set.setOf_and,Set.setOf_forall]
    apply IsClosed.inter
    · refine isClosed_iInter fun u => IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)
      exact isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) (by fun_prop)
  have compact : IsCompact good := by
    refine (isCompact_Icc (a := (0 : Ω → OutputCap X → ℝ)) (b := 1)).of_isClosed_subset closed ?_
    intro K hk
    refine ⟨fun i => (hk.1 i).1,fun i u => ?_⟩
    change K i u ≤ 1
    rw [← (hk.1 i).2]
    exact single_le_sum (fun j _ => (hk.1 i).1 j) (mem_univ _)
  have eq : channels P x y = (fun K => pt P y K) '' good := by
    ext p
    constructor
    · rintro ⟨_,_,K,h,b,rfl⟩
      obtain ⟨M,l,e,a⟩ := visible_cap P x y K h b
      exact ⟨M,⟨l,e⟩,a⟩
    rintro ⟨K,⟨h,b⟩,rfl⟩
    exact ⟨_,inferInstance,K,h,b,rfl⟩
  rw [eq]
  apply compact.image
  unfold pt rate value residual H DelayedInformation.joint out
  fun_prop

#print axioms channels_compact
end DelayedInformation.Blocks

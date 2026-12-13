import ExactPoint

/-! No row-constant channel can improve upon revealing the visible input. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  (P : Source Ω) (x : Ω → X) (y : Ω → Y)

theorem known_cond : residual P y (code x) = cond P y x := by
  simp only [residual,cond,H,Fintype.sum_prod_type,DelayedInformation.joint,
    mass,out,cell,sum_filter,code,pair,Prod.mk.injEq,ite_and,mul_ite,mul_one,mul_zero]

theorem visible_bound : ∀ p ∈ channels P x y, sides (value P y (code x)) p := by
  classical
  rintro _ ⟨U,_,K,st,read,rfl⟩
  refine ⟨(dataProcessing P y K st).1,?_⟩
  obtain ⟨D,_,_,W,f,_,h⟩ := lemma2 P K st
  have l := cond_refine (cross P W) (firstY y) (simulated f) (firstY x &ₘ Prod.snd)
    (by
      intro a b e
      have i : x a.1 = x b.1 := congrArg Prod.fst e
      have j : a.2 = b.2 := congrArg (fun p : X × D => p.2) e
      rw [simulated,simulated,h.localRows a.1 b.1 (read _ _ i),j])
  rw [simulated_cond P W K f h.law,with_seed_cond] at l
  change avg W (fun _ => cond P y x) ≤ residual P y K at l
  rw [avg_const] at l
  change H P y - residual P y K ≤ H P y - residual P y (code x)
  rw [known_cond]
  exact sub_le_sub_left l _

theorem visible_graph : ExactGraph (channels P x y) (H P x) (best (channels P x y)) := by
  classical
  refine exact_point (channels_compact _ _ _) (channels_convex _ _ _)
    ⟨Unit,inferInstance,_,code_ok (fun _ => ()),fun _ _ _ => rfl,code_zero P y ()⟩
    ⟨X,inferInstance,_,code_ok x,?_,?_⟩ (visible_bound P x y)
  · intro a b e
    funext u
    simp only [code,e]
  simp only [pt,code_rate]

#print axioms visible_graph
end DelayedInformation.Blocks

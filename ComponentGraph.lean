import VisibleGraph

/-! Product channels can reveal the entire visible vector, even with
a noisy observation. Their hull remains within the joint region. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks


variable {J Y : Type} [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
    {W E : J → Type} [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
    (Q : ∀ j, Source (W j)) (a : ∀ j, W j → E j) (b : (∀ j, W j) → Y)


omit [∀ j, DecidableEq (W j)] in
theorem component_graph : ExactGraph (componentSet Q a b) (componentH Q a)
    (best (allowed Q b (access a))) := by
  classical
  have cv : Convex ℝ (componentSet Q a b) := convex_convexHull ℝ _
  have sb : componentSet Q a b ⊆ channels (independent Q) (collect a) b := by
    apply convexHull_min _ (channels_convex _ _ _)
    rintro _ ⟨V,_,K,st,bl,rfl⟩
    refine ⟨_,inferInstance,_,joint_kernel K st,?_,rfl⟩
    intro u v e
    funext t
    exact prod_congr rfl fun i _ => congrFun (bl i _ _ (congrFun e i)) _
  have eq : best (allowed Q b (access a)) = best (componentSet Q a b) := by
    funext r
    unfold best vals
    rw [cv.convexHull_eq]
    rfl
  rw [eq]
  refine exact_point (compact_plane (allowed_zero _ _ _) (blind_compact _ _ _)) cv
    (subset_convexHull ℝ _ (allowed_zero _ _ _)) ?_ (fun p hp => visible_bound _ _ _ p (sb hp))
  let K : Family W E := fun j => code (a j)
  have e : together K = code (collect a) := by
    funext x u
    simp only [together,K,collect,code,Fintype.prod_boole,funext_iff]
  apply subset_convexHull
  refine ⟨E,inferInstance,K,fun _ => code_ok _,?_,?_⟩
  · intro i x y h
    funext t
    change a i x = a i y at h
    simp only [K,code,h]
  rw [e,pt,code_rate,collect_H]
  rfl

#print axioms component_graph
end DelayedInformation.Blocks

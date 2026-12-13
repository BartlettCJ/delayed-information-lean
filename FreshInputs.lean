import Panels
import Bank

/-! Fresh arrivals in an arbitrary prefix. The earlier state need only
be a function of the visible histories. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ω X Y : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
variable (P : ∀ i, Source (Ω i)) (x : ∀ i, Ω i → X i) (y : ∀ i, Ω i → Y i)
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
variable (g : (∀ i, Ω i) → A) (f : (∀ i, Ω i) → D)

variable {Z : ι → Type} [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    (z : ∀ i, Ω i → Z i)

omit [∀ i, DecidableEq (Ω i)] in
theorem collect_cond : cond (independent P) (collect x) (collect y) =
    ∑ i, cond (P i) (x i) (y i) := by
  unfold cond
  rw [sameH _ (collect x &ₘ collect y) (collect fun i => x i &ₘ y i) (by
    intro u v
    simp only [collect,pair,Prod.mk.injEq,funext_iff,forall_and]),collect_H,collect_H,
    sum_sub_distrib]

omit [∀ i, DecidableEq (Ω i)] in
theorem fresh_cond (read : ∀ u v, collect z u = collect z v → g u = g v)
    (free : ∀ i, (∀ u v, x i u = x i v) ∨ (∀ u v, z i u = z i v)) :
    cond (independent P) (collect x) (g &ₘ collect y) =
      cond (independent P) (collect x) (collect y) := by
  apply le_antisymm (cond_refine _ _ (collect y) _ fun _ _ e => congrArg Prod.snd e)
  refine le_trans ?_ (cond_refine _ _ _ (collect fun i => z i &ₘ y i) ?_)
  · rw [collect_cond,collect_cond]
    apply sum_le_sum
    intro i _
    rcases free i with a|a
    · rw [cond_of_function _ _ _ (fun u v _ => a u v)]
      exact cond_nn _ _ _
    apply cond_refine
    exact fun u v e => Prod.ext (a _ _) e
  intro u v e
  exact Prod.ext (read u v (funext fun i => congrArg Prod.fst (congrFun e i)))
    (funext fun i => congrArg Prod.snd (congrFun e i))

omit [∀ i, DecidableEq (Ω i)] in
theorem fresh_chain (read : ∀ u v, collect z u = collect z v → g u = g v)
    (free : ∀ i, (∀ u v, x i u = x i v) ∨ (∀ u v, z i u = z i v)) :
    cond (independent P) (g &ₘ collect x) (collect y) =
      cond (independent P) g (collect y) + cond (independent P) (collect x) (collect y) := by
  have e : cond (independent P) (g &ₘ collect x) (collect y) =
      cond (independent P) (collect x &ₘ g) (collect y) := by
    unfold cond
    congr 1
    apply sameH
    simp [pair,and_comm]
  rw [e,chain,fresh_cond P x y g z read free]

omit [∀ i, DecidableEq (Ω i)] in
theorem collect_delta (i : ι) :
    delta P x (collect y) i = H (P i) (y i) - cond (P i) (y i) (x i) := by
  unfold delta panel
  rw [collect_cond,collect_cond,← sum_sub_distrib,sum_eq_single i]
  · have a : panelAt x (prior i) i = fun _ => none := by
      funext v; simp [panelAt,prior]
    rw [a,cond_const]
    congr 1
    apply cond_equiv
    simp [panelAt]
  · intro j _ ne
    have e : panelAt x (insert i (prior i)) j = panelAt x (prior i) j := by
      funext v; simp [panelAt,ne]
    rw [e,sub_self]
  exact fun h => False.elim (h (mem_univ _))

omit [∀ i, DecidableEq (Ω i)] in
theorem fresh_delta (read : ∀ u v, collect z u = collect z v → g u = g v)
    (free : ∀ i, (∀ u v, y i u = y i v) ∨ (∀ u v, z i u = z i v)) (i : ι) :
    delta P x (g &ₘ collect y) i = delta P x g i + delta P x (collect y) i := by
  simp only [delta,panel,fresh_chain P y _ g z read free]
  ring

omit [∀ i, DecidableEq (Ω i)] in
theorem disjoint_input (free : ∀ i, (∀ u v, x i u = x i v) ∨ (∀ u v, y i u = y i v)) :
    cond (independent P) (collect x) (collect y) = H (independent P) (collect x) := by
  rw [collect_cond,collect_H]
  apply sum_congr rfl
  intro i _
  rcases free i with a|a
  · rw [cond_of_function _ _ _ (fun u v _ => a u v),
      sameH _ (x i) (fun _ => ()) (fun u v => iff_of_true (a u v) rfl),entropy_const]
  rw [cond_equiv _ _ (fun _ => ()) (fun u v => iff_of_true (a u v) rfl),cond_const]
end DelayedInformation.Blocks

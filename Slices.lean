import AggregationBridge

/-! Replace one independent block by a fresh draw and grant the decoder
all the others. A log-loss argument controls each fixed background. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι]
variable {X V : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (V i)]
variable [∀ i, DecidableEq (V i)]
variable (P : ∀ i, Source (X i))

def collect (m : ∀ i, X i → V i) (x : ∀ i, X i) (i : ι) := m i (x i)

theorem fresh (i : ι) (g : (∀ i, X i) → ℝ) :
    (∑ z, (independent P).p z * ∑ a, (P i).p a * g (Function.update z i a)) =
      ∑ z, (independent P).p z * g z := by
  let flip (p : (∀ j, X j) × X i) := (Function.update p.1 i p.2, p.1 i)
  have inv : Function.Involutive flip := by
    intro p
    simp [flip]
  let w := fun p : (∀ j, X j) × X i =>
    (independent P).p p.1 * ((P i).p p.2 * g (Function.update p.1 i p.2))
  have one (z : ∀ j, X j) (a : X i) :
      w (flip (z,a)) = (independent P).p z * g z * (P i).p a := by
    simp only [w,flip,Function.update_idem,Function.update_eq_self]
    change (∏ j, (P j).p (Function.update z i a j)) *
      ((P i).p (z i) * g z) = (∏ j, (P j).p (z j)) * g z * (P i).p a
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self,
      ← mul_prod_erase _ (fun j => (P j).p (z j)) (mem_univ i)]
    have e : (∏ j ∈ univ.erase i, (P j).p (Function.update z i a j)) =
        ∏ j ∈ univ.erase i, (P j).p (z j) := by
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [e]
    ring
  have q : ∑ p, w (flip p) = ∑ p, w p := Equiv.sum_comp inv.toPerm w
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at q
  simp_rw [one,← mul_sum,(P i).total,mul_one] at q
  simp only [mul_sum]
  exact q.symm

variable [Fintype Y] [DecidableEq Y]
variable (f : (∀ i, X i) → Y) (m : ∀ i, X i → V i)

omit [Fintype ι] [∀ i, Fintype (X i)] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem collect_update (z : ∀ j, X j) (i : ι) (a : X i) :
    collect m (Function.update z i a) =
      Function.update (collect m z) i (m i a) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [collect]
  · simp [collect, Function.update_of_ne h]

theorem slice_bound (i : ι) :
    (∑ z, (independent P).p z * cond (P i) (fun a => f (Function.update z i a)) (m i)) ≤
       cond (independent P) f (collect m) := by
  let score := pred (independent P) f (collect m)
  let g := fun x => -log (score (collect m x) (f x))
  rw [cond_expand]
  change _ ≤ ∑ z, (independent P).p z * g z
  rw [← fresh P i g]
  apply sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ ((independent P).pos z).le
  let q := fun v => score (Function.update (collect m z) i v)
  have h (a : X i) : 0 < q (m i a) (f (Function.update z i a)) := by
    unfold q
    rw [← collect_update]
    exact pred_pos _ _ _ _
  have b := score_bound (P i) (fun a => f (Function.update z i a)) (m i) q
    (fun _ => pred_nn _ _ _ _) (fun _ => pred_sum _ _ _ _) h
  simpa only [g,q,collect_update] using b

#print axioms slice_bound
end DelayedInformation.Blocks

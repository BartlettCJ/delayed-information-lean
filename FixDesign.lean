import IndexBounds

/-! Selecting a single deterministic table for an arbitrary observation. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {X Y M D U J : Type} [Fintype X] [Fintype M] [Fintype D] [Fintype Y]
  [DecidableEq M] [DecidableEq D] [DecidableEq Y] [Fintype U] [DecidableEq U]
  [Fintype J] [DecidableEq J]
variable (P : Source X) (W : Source D) (y : X → Y) (m : X × D → M)

theorem fix_design :
    ∃ d, cond P y (fun x => m (x,d)) ≤ cond (cross P W) (firstY y) (m &ₘ Prod.snd) := by
  let R := pred (cross P W) (firstY y) (m &ₘ Prod.snd)
  let score := fun d x => -log (R (m (x,d),d) (y x))
  letI : Nonempty D := by
    by_contra h
    haveI := not_nonempty_iff.mp h
    have e := W.total
    simp at e
  obtain ⟨d,_,hd⟩ := exists_min_image univ (fun d => avg P (score d)) univ_nonempty
  have u : avg P (score d) ≤ ∑ t, W.p t * avg P (score t) := by
    rw [← one_mul (avg P (score d)),← W.total,sum_mul]
    exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hd t ht) (W.pos t).le
  refine ⟨d,?_⟩
  have b : cond P y (fun x => m (x,d)) ≤ avg P (score d) :=
    score_bound P y _ (fun v => R (v,d)) (fun _ => pred_nn _ _ _ _)
      (fun _ => pred_sum _ _ _ _) (fun x => pred_pos (cross P W) (firstY y) (m &ₘ Prod.snd) (x,d))
  apply (b.trans u).trans_eq
  rw [cond_expand,Fintype.sum_prod_type,sum_comm]
  simp only [avg,mul_sum,cross,firstY,score,pair,R,mul_assoc]
  apply sum_congr rfl
  intro x _
  exact sum_congr rfl fun d _ => mul_left_comm _ _ _

theorem fix_decoded (K : X → U → ℝ) (f : X → D → U)
    (j : X × D → J) (law : ∀ x, mass W (f x) = K x)
    (dec : ∀ x z, m x = m z → j x = j z → x.2 = z.2 → simulated f x = simulated f z) :
    ∃ d, value P y K - H (cross P W) j ≤ H P y - cond P y (fun x => m (x,d)) := by
  obtain ⟨d,hd⟩ := fix_design P W y m
  have u := decode_cond (cross P W) (firstY y) m j Prod.snd (simulated f) dec
  rw [simulated_cond P W K f law] at u
  refine ⟨d,?_⟩
  unfold value
  linarith only [hd,u]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B V : ι → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)]

omit [∀ i, Fintype (A i)] [∀ i, Fintype (V i)] in
theorem drawn_mass (W : ∀ i, Source (B i)) (g : ∀ i, A i → B i → V i)
    (x : ∀ i, A i) (v : ∀ i, V i) :
    mass (independent W) (collect (fun i => g i (x i))) v =
      ∏ i, mass (W i) (g i (x i)) (v i) := by
  simp only [mass,cell,sum_filter,independent]
  rw [Fintype.prod_sum (fun i d => if g i (x i) d = v i then (W i).p d else 0)]
  apply sum_congr rfl
  intro d _
  simp only [prod_ite_zero,mem_univ,forall_true_left,collect,funext_iff]

theorem cross_collect (Q : ∀ i, Source (A i)) (W : ∀ i, Source (B i))
    (g : ∀ i, A i × B i → V i) :
    H (cross (independent Q) (independent W)) (fun z i => g i (z.1 i,z.2 i)) =
    ∑ i, H (cross (Q i) (W i)) (g i) := by
  rw [← collect_H (fun i => cross (Q i) (W i)) g]
  let e : ((∀ i, A i) × (∀ i, B i)) ≃ (∀ i, A i × B i) :=
    ⟨fun z i => (z.1 i,z.2 i), fun z => (fun i => (z i).1,fun i => (z i).2),
      fun _ => rfl,fun _ => rfl⟩
  unfold H
  apply sum_congr rfl
  intro v _
  congr 1
  simp only [mass,cell,sum_filter]
  apply Fintype.sum_equiv e
  intro z
  simp only [e,Equiv.coe_fn_mk,collect,cross,independent,prod_mul_distrib]
  rfl

#print axioms fix_decoded
end DelayedInformation.Blocks

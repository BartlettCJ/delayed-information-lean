import BlockCoordinates
import UpperEndpoint

/-! Both finite comparisons of Theorem 11. The constants are
chosen before the block length and the product memory budget. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]
variable (P : ∀ i, Source (X i)) (f : (∀ i, X i) → Y)

/-- Uniform entropy contraction. The message may depend on the whole local block. -/
theorem component_contraction (i : ι) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n B : ℕ) (d : Allocation ι B) (m : ∀ j, Block n (X j) → Msg d j),
      ε * cond (blocks P n i) (m i) (repeatLabel n (part f) i) ≤
        cond (independent (blocks P n)) (collect m) (observe n f) := by
  let a := fun x : ∀ j, X j => x i
  let c := fun x : ∀ j, X j => part f i (x i)
  obtain ⟨K,pos,ctl⟩ := graph_bound (independent P) a f c (connected_part f i)
  refine ⟨K⁻¹,inv_pos.mpr pos,?_⟩
  intro n B d m
  let L := fun x : ArrayX n X => m i (x i)
  let W := independent (blocks P n)
  have h := tensor (atTime P n) L a f c (fun _ _ h => congrArg (part f i) h)
    (fun x z h => congrFun (part_factors f x z h) i)
    (off_time P n) (inj_time P n) pos ctl
  have zero : cond W L (fun x => x i) = 0 :=
    cond_of_function W L _ (fun _ _ h => congrArg (m i) h)
  change cond W L (fun x => repeatLabel n (part f) i (x i)) ≤
    K * (cond W L (fun x => x i) + cond W L (observe n f)) at h
  rw [zero,zero_add] at h
  rw [inv_mul_le_iff₀ pos, ← marginal_cond (blocks P n) i]
  exact h.trans (mul_le_mul_of_nonneg_left
    (output_le _ _ _ _ (fun _ _ e => congrFun e i)) pos.le)

theorem lowerEndpoint [Nonempty ι] :
    ∃ a : ℝ, 0 < a ∧ ∀ (n B : ℕ), 1 ≤ B →
      let D := aggregate (blocks P n) (repeatLabel n (part f)) B
      let L := ∑ i, H (P i) (part f i)
      let g := log B - relevance (blocks P n) (observe n f) B
      a * (log B - n * L + D) ≤ g ∧ g ≤ log B - n * L + D := by
  choose ε pos h using component_contraction P f
  refine ⟨min 1 (∑ i, (ε i)⁻¹)⁻¹,
    lt_min one_pos (inv_pos.mpr (sum_pos (fun i _ => inv_pos.mpr (pos i)) univ_nonempty)),?_⟩
  intro n B hb
  have lower := lower_converse (blocks P n) (repeatLabel n (part f)) (observe n f)
    hb ε pos (fun d m i => h i n B d m)
  have upper := lower_achieve (blocks P n) (repeatLabel n (part f)) (observe n f)
    hb (parts_common f n)
  rw [repeated_entropy] at lower upper
  exact ⟨lower,upper⟩

omit [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)] in
/-- H(Y^n) = n H(Y), including constant observations. -/
theorem output_entropy (n : ℕ) :
    H (independent (blocks P n)) (observe n f) = n * H (independent P) f := by
  have r := collect_H (fun _ : Fin n => independent P) (fun _ => f)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at r
  rw [← r]
  unfold H
  apply sum_congr rfl
  intro y _
  congr 1
  have t := reindex P n (fun x => if observe n f x = y then (1:ℝ) else 0)
  simpa only [mass,cell,sum_filter,mul_ite,mul_one,mul_zero] using t

theorem theorem11_finite [Nonempty ι] :
    ∃ a d : ℝ, 0 < a ∧ 0 < d ∧ ∀ (n B : ℕ), 1 ≤ B →
      let V := relevance (blocks P n) (observe n f) B
      let L := ∑ i, H (P i) (part f i)
      let C := aggregate (blocks P n) (repeatLabel n (part f)) B
      let T := aggregate (blocks P n) (repeatLabel n (row f)) B
      let r := log B - n * L + C
      let h := n * H (independent P) f
      (a * r ≤ log B - V ∧ log B - V ≤ r) ∧
      (d * T ≤ h - V ∧ h - V ≤ T) := by
  obtain ⟨a,ha,t⟩ := lowerEndpoint P f
  obtain ⟨d,hd,u⟩ := upperEndpoint P f
  refine ⟨a,d,ha,hd,fun n B hb => ⟨t n B hb,?_⟩⟩
  have e := u n B hb
  dsimp only at e
  rw [output_entropy] at e
  exact e

#print axioms component_contraction
#print axioms lowerEndpoint
#print axioms theorem11_finite
end DelayedInformation.Blocks

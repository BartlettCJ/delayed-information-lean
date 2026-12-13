import Budget

/-! Finite upper endpoint comparison of Theorem 11, equation (10).
The comparison constant is the inverse of the sum of reciprocals of the
minimum other-input masses. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι]
variable {X T : ι → Type} [∀ i, Fintype (X i)]
variable [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
variable [Fintype Y] [DecidableEq Y] {B : ℕ}
variable (P : ∀ i, Source (X i)) (t : ∀ i, X i → T i) (f : (∀ i, X i) → Y)

theorem upper_achieve (hb : 1 ≤ B)
    (reads : ∀ x z, collect t x = collect t z → f x = f z) :
    H (independent P) f - relevance P f B ≤ aggregate P t B := by
  apply le_aggregate P t hb
  intro d
  obtain ⟨g,e⟩ := best_labels P t d
  let m := fun i => g i ∘ t i
  have h := feasible_le P f d m
  have le := output_le (independent P) f (collect t) (collect m) reads
  have eq : H (independent P) (collect t &ₘ collect m) = H (independent P) (collect t) := by
    apply sameH
    intro x z
    exact ⟨fun he => congrArg Prod.fst he,fun he =>
      Prod.ext he (funext fun i => congrArg (g i) (congrFun he i))⟩
  rw [e]
  apply le_trans (sub_le_comm.mpr h)
  refine le.trans ?_
  rw [cond,eq]

theorem upper_converse [Nonempty ι] (hb : 1 ≤ B) (γ : ι → ℝ) (pos : ∀ i, 0 < γ i)
    (h : ∀ (d : Allocation ι B) (m : ∀ i, X i → Msg d i) (i : ι),
      γ i * cond (P i) (t i) (m i) ≤ cond (independent P) f (collect m)) :
    (∑ i, (γ i)⁻¹)⁻¹ * aggregate P t B ≤ H (independent P) f - relevance P f B := by
  rw [le_sub_comm]
  apply csSup_le (gains_ne P f hb)
  rintro _ ⟨d,m,rfl⟩
  apply sub_le_sub_left
  apply le_trans _ (harmonic γ pos _ _ (h d m))
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sum_nonneg (fun i _ => (inv_pos.mpr (pos i)).le)))
  exact (aggregate_le _ _ d).trans (sum_le_sum fun i _ => loss_le _ _ (m i))

variable [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)] (n : ℕ)

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y] in
theorem rows_determine (x z : ArrayX n X)
    (h : collect (repeatLabel n (row f)) x = collect (repeatLabel n (row f)) z) :
    observe n f x = observe n f z := by
  funext k
  exact row_factors f (letter n x k) (letter n z k)
    (funext fun i => congrFun (congrFun h i) k)

omit [∀ i, DecidableEq (X i)] in
theorem row_constants :
    ∃ γ : ι → ℝ, (∀ i, 0 < γ i) ∧ ∀ i v, γ i ≤ others P i v := by
  have h (i : ι) : ∃ r : ℝ, 0 < r ∧ ∀ v, r ≤ others P i v := by
    obtain ⟨v,_,hv⟩ := exists_min_image univ (others P i) univ_nonempty
    exact ⟨_,others_pos P i v,fun u => hv u (mem_univ _)⟩
  choose γ hγ he using h
  exact ⟨γ,hγ,he⟩

theorem upperEndpoint [Nonempty ι] :
    ∃ d : ℝ, 0 < d ∧ ∀ (n B : ℕ), 1 ≤ B →
      let D := aggregate (blocks P n) (repeatLabel n (row f)) B
      let r := H (independent (blocks P n)) (observe n f) -
        relevance (blocks P n) (observe n f) B
      d * D ≤ r ∧ r ≤ D := by
  obtain ⟨γ,pos,h⟩ := row_constants P
  refine ⟨(∑ i, (γ i)⁻¹)⁻¹,
    inv_pos.mpr (sum_pos (fun i _ => inv_pos.mpr (pos i)) univ_nonempty),?_⟩
  intro n B hb
  exact ⟨upper_converse _ _ _ hb γ pos (fun _ m i => row_block P n f m i (h i)),
    upper_achieve _ _ _ hb (rows_determine f n)⟩

#print axioms upperEndpoint
end DelayedInformation.Blocks

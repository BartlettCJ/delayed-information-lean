import Budget

/-! Finite lower-endpoint comparison from componentwise entropy contraction. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι]
variable {X T : ι → Type} [∀ i, Fintype (X i)]
variable [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
variable [Fintype Y] [DecidableEq Y] {B : ℕ}
variable (P : ∀ i, Source (X i)) (c : ∀ i, X i → T i) (f : (∀ i, X i) → Y)

theorem mutual_symm {Ω A D : Type} [Fintype Ω] [Fintype A] [Fintype D]
    [DecidableEq A] [DecidableEq D] (Q : Source Ω) (a : Ω → A) (b : Ω → D) :
    H Q a - cond Q a b = H Q b - cond Q b a := by
  unfold cond
  rw [swapH Q a b]
  ring

theorem lower_achieve (hb : 1 ≤ B)
    (common : ∀ x z, f x = f z → collect c x = collect c z) :
    log B - relevance P f B ≤ log B - H (independent P) (collect c) + aggregate P c B := by
  rw [← sub_le_iff_le_add']
  apply le_aggregate _ _ hb
  intro d
  obtain ⟨g,e⟩ := best_labels P c d
  let m := fun i => g i ∘ c i
  have h := feasible_le P f d m
  rw [mutual_symm, cond_of_function _ _ f (by
    intro x z he
    exact funext fun i => congrArg (g i) (congrFun (common x z he) i)), sub_zero] at h
  change sumLoss P c d = H (independent P) (collect c) - H (independent P) (collect m) at e
  linarith

theorem lower_converse [Nonempty ι] (hb : 1 ≤ B)
    (ε : ι → ℝ) (pos : ∀ i, 0 < ε i)
    (contract : ∀ (d : Allocation ι B) (m : ∀ i, X i → Msg d i) (i : ι),
      ε i * cond (P i) (m i) (c i) ≤ cond (independent P) (collect m) f) :
    min 1 (∑ i, (ε i)⁻¹)⁻¹ *
      (log B - H (independent P) (collect c) + aggregate P c B) ≤
      log B - relevance P f B := by
  let a := min 1 (∑ i, (ε i)⁻¹)⁻¹
  have posA : 0 ≤ a := le_min zero_le_one (inv_nonneg.mpr
    (sum_nonneg (fun i _ => (inv_pos.mpr (pos i)).le)))
  rw [le_sub_comm]
  apply csSup_le (gains_ne P f hb)
  rintro _ ⟨d,m,rfl⟩
  let Q := independent P
  let M := collect m
  have cm : a * ∑ i, cond (P i) (m i) (c i) ≤ cond Q M f :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sum_nonneg (fun i _ => cond_nn _ _ _))).trans
      (harmonic ε pos _ _ (contract d m))
  have cost : a * (log B - H Q M) ≤ log B - H Q M :=
    mul_le_of_le_one_left (sub_nonneg.mpr (capacity P d m)) (min_le_left _ _)
  have sums : aggregate P c B ≤ H Q (collect c) - H Q M +
      ∑ i, cond (P i) (m i) (c i) := by
    apply (aggregate_le _ _ d).trans
    unfold Q M
    rw [collect_H, collect_H, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have u := loss_le (P i) (c i) (m i)
    have v := mutual_symm (P i) (c i) (m i)
    linarith
  have t := mul_le_mul_of_nonneg_left sums posA
  rw [mutual_symm]
  change H Q M - cond Q M f ≤ (log B - a * (log B - H Q (collect c) + aggregate P c B))
  linarith

variable [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [DecidableEq ι] [Fintype ι]
  [Fintype Y] [DecidableEq Y] in
theorem parts_common (n : ℕ) (x z : ArrayX n X)
    (h : observe n f x = observe n f z) :
    collect (repeatLabel n (part f)) x = collect (repeatLabel n (part f)) z :=
  funext fun i => funext fun k =>
    congrFun (part_factors f (letter n x k) (letter n z k) (congrFun h k)) i

omit [∀ i, Nonempty (X i)] in
theorem repeated_entropy (g : ∀ i, X i → X i) (n : ℕ) :
    H (independent (blocks P n)) (collect (repeatLabel n g)) = n * ∑ i, H (P i) (g i) := by
  rw [collect_H,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have e := label_entropy (fun _ : Fin n => P i) (fun _ => g i)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using e

#print axioms lower_converse
end DelayedInformation.Blocks

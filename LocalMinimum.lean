import LocalComparison
import OrdinaryMinimum
import Triangle

/-! The local programme also attains its optimum. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {W E : ∀ i, J i → Type} [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    [∀ i j, Fintype (E i j)] [∀ i j, DecidableEq (E i j)]
    {Y : ι → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (Q : ∀ i j, Source (W i j)) (a : ∀ i j, W i j → E i j)
    (b : ∀ i, (∀ j, W i j) → Y i)
variable {T : ℕ} (τ : Clock ι T)
variable (n : ι → ℕ) (c h κ B : ℕ → ℝ)


omit [∀ i j, DecidableEq (W i j)] in
theorem localPlans_min (nb : ∀ t, 0 ≤ B t) :
    IsLeast (localPlans Q a b τ n c h κ B) (sInf (localPlans Q a b τ n c h κ B)) := by
  apply Clock.plans_min
  · exact fun i => compact_plane (allowed_zero _ _ _) (blind_compact _ _ _)
  · exact fun i => subset_convexHull ℝ _ (allowed_zero _ _ _)
  · exact fun i => sum_nonneg fun _ _ => H_nn _ _
  exact nb

#print axioms localPlans_min
end DelayedInformation.Blocks

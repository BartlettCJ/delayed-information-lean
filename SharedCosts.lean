import LocalAttained
import CommonWorld

/-! Theorem 10, operational saving on the common product space. -/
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


theorem theorem10_costs (nb : ∀ t, 0 ≤ B t) (hc : ∀ t, 0 ≤ c t)
    (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t) :
    let F := sInf (combinedPlans τ n c h κ B Q a b)
    let G := sInf (localPlans Q a b τ n c h κ B)
    IsLeast (combinedPlans τ n c h κ B Q a b) F ∧ IsLeast (localPlans Q a b τ n c h κ B) G ∧
    ∃ C : ℝ, ∀ m : ℕ, 0 < m → ∀ ceil, ∃ J L,
      IsLeast (combinedPrices τ n c h κ B Q a b m ceil) J ∧
      IsLeast (localMachines Q a b τ n c h κ B m ceil) L ∧
      J ≤ L ∧ m*G ≤ L ∧ L ≤ m*G + √(m:ℝ)*C ∧
      |(L-J)-m*(G-F)| ≤ √(m:ℝ)*C := by
  obtain ⟨u,C,joint,_⟩ := theorem1_attained (fun i => independent (Q i)) (fun i => collect (a i))
    b τ n c h κ B nb hc hh hk
  obtain ⟨v,D,loc⟩ := local_attained Q a b τ n c h κ B nb hc hh hk
  refine ⟨u,v,max C D,fun m hm ceil => ?_⟩
  obtain ⟨J,_,hj,_,jl,jm,ju⟩ := joint m hm ceil
  obtain ⟨L,hl,ll,lu⟩ := loc m hm ceil
  rw [common_prices] at hj
  exact ⟨J,L,hj,hl,hj.2 (local_subset τ n c h κ B Q a b m ceil hl.1),ll,
    lu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) (sqrt_nonneg _))),
    price_gap ⟨jl,jm.trans ju⟩ ⟨ll,lu⟩⟩

#print axioms theorem10_costs
end DelayedInformation.Blocks

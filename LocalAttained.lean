import JobCodes

/-! Theorem 10, operational bounds without a coding or optimality hypothesis. -/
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


theorem local_attained (nb : ∀ t, 0 ≤ B t) (hc : ∀ t, 0 ≤ c t)
    (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t) :
    let V := sInf (localPlans Q a b τ n c h κ B)
    IsLeast (localPlans Q a b τ n c h κ B) V ∧
    ∃ C : ℝ, ∀ m : ℕ, 0 < m → ∀ ceil, ∃ L,
      IsLeast (localMachines Q a b τ n c h κ B m ceil) L ∧
      m*V ≤ L ∧ L ≤ m*V + √(m:ℝ)*C := by
  intro V
  have opt := localPlans_min Q a b τ n c h κ B nb
  refine ⟨opt,?_⟩
  obtain ⟨p,mem,w,sync,fit,e⟩ := opt.1
  have best : ∀ z ∈ localPlans Q a b τ n c h κ B, (∑ i, scheduleCost (w i) c h κ) ≤ z :=
    fun _ l => e.le.trans (opt.2 l)
  choose C _ codes using fun i => job_codes (Q i) (a i) (b i) (n i) (mem i)
  refine ⟨localCoefficient Q a n c h p w C,?_⟩
  intro m hm ceil
  obtain ⟨_,L,u,l,b'⟩ := local_comparison Q a b τ n c h κ B p w C m hm nb hc hh hk
    sync fit mem best codes ceil
  rw [show V = _ from e.symm]
  exact ⟨L,u,l,b'⟩

#print axioms local_attained
end DelayedInformation.Blocks

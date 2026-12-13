import Components

/-! Theorem 10, finite lower comparison with the componentwise programme. -/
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

def localPlans :=
  τ.plans n (fun i => componentH (Q i) (a i)) (fun i => componentSet (Q i) (a i) (b i)) c h κ B

def localMachines (m : ℕ) (ceil : Bool) :=
  τ.localPrices (fun i => independent (blocks (Q i) (m*n i)))
    (fun i => productInputs (a i) (m*n i)) (fun i => observe (m*n i) (b i))
    c h κ B (fun i => component (a i) (m*n i)) m ceil

theorem local_minimum (m : ℕ) (ceil : Bool) :
    ∃ z, IsLeast (localMachines Q a b τ n c h κ B m ceil) z := by
  let R := independent (fun i => independent (blocks (Q i) (m*n i)))
  apply minimum_bill R T c h κ ceil
  · let s := fun (_ : ℕ) (_ : ∀ i, ArrayX (m*n i) (W i)) => ()
    refine ⟨_,fun _ => Unit,inferInstance,inferInstance,s,?_,?_,rfl⟩
    · refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ _ _ _ => rfl,fun t _ => ?_⟩
      exact (card_le_univ _).trans ((le_of_eq Fintype.card_unit).trans (states_pos _))
    refine ⟨fun _ _ => Unit,inferInstance,fun _ _ _ => (),
      fun _ _ _ _ _ _ _ _ => rfl,by simp [s],?_⟩
    intro i t _
    exact ⟨fun _ => Unit,inferInstance,fun _ _ => (),fun _ _ _ _ => rfl,
      fun _ _ => iff_of_true rfl rfl⟩
  rintro _ ⟨_,_,_,S,_,_,rfl⟩
  exact bill_exists _ _ _ S _ _ _ _ _

theorem theorem10_lower (m : ℕ) (hm : 0 < m) (nb : ∀ t, 0 ≤ B t)
    (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t) (ceil : Bool) :
    ∃ z, IsLeast (localMachines Q a b τ n c h κ B m ceil) z ∧
      ∃ v ∈ localPlans Q a b τ n c h κ B, m*v ≤ z := by
  obtain ⟨z,hz⟩ := local_minimum Q a b τ n c h κ B m ceil
  refine ⟨z,hz,?_⟩
  exact τ.local_bound (fun i => independent (blocks (Q i) (m*n i)))
    (fun i => productInputs (a i) (m*n i)) (fun i => observe (m*n i) (b i))
    n c h κ B (fun i => component (a i) (m*n i))
    (fun i => componentSet (Q i) (a i) (b i)) m
    (fun i => componentH (Q i) (a i)) hm nb hc hh hk (fun i => component_entropy _ _ _ _)
    (fun i V _ _ u e => component_output (Q i) (a i) (b i) _ _ V u e) ceil hz.1

#print axioms theorem10_lower
end DelayedInformation.Blocks

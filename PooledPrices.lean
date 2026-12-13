import ComponentGraph
import SharedCosts

/-! Pooled optima with the very same values as the machine comparisons. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

section
variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ω X Y : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
variable (P : ∀ i, Source (Ω i)) (x : ∀ i, Ω i → X i) (y : ∀ i, Ω i → Y i)
variable {T : ℕ} (τ : Clock ι T)
variable (n : ι → ℕ) (c h κ B : ℕ → ℝ)

omit [∀ i, DecidableEq (Ω i)] in
theorem theorem1_pool (hn : ∀ i, 0 < n i) (nb : ∀ t, 0 ≤ B t) (hc : ∀ t, 0 ≤ c t)
    (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t) :
    let M := τ.pool n (fun i => H (P i) (x i)) c h κ B hc hh hk
    let k := Clock.need n (fun i => H (P i) (x i)) (fun i => best (channels (P i) (x i) (y i)))
    ∃ z q, Ledger.Opt M k z q ∧ Ledger.total M k z q = sInf (τ.ordinary P x y n c h κ B) :=
  τ.pool_min n _ _ c h κ B hc hh hk hn nb _ (fun _ => visible_graph _ _ _)
    (ordinary_min P x y τ n c h κ B nb)

end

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
theorem theorem10_pool (hn : ∀ i, 0 < n i) (nb : ∀ t, 0 ≤ B t) (hc : ∀ t, 0 ≤ c t)
    (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t) :
    let M := τ.pool n (fun i => componentH (Q i) (a i)) c h κ B hc hh hk
    let F := Clock.need n (fun i => componentH (Q i) (a i)) (fun i => best (channels (independent (Q i)) (collect (a i)) (b i)))
    let G := Clock.need n (fun i => componentH (Q i) (a i)) (fun i => best (allowed (Q i) (b i) (access (a i))))
    (∃ z q, Ledger.Opt M F z q ∧ Ledger.total M F z q = sInf (combinedPlans τ n c h κ B Q a b)) ∧
    (∃ z q, Ledger.Opt M G z q ∧ Ledger.total M G z q = sInf (localPlans Q a b τ n c h κ B)) := by
  have e := theorem1_pool (fun i => independent (Q i)) (fun i => collect (a i)) b
    τ n c h κ B hn nb hc hh hk
  have l : (fun i => H (independent (Q i)) (collect (a i))) =
      (fun i => componentH (Q i) (a i)) := funext fun _ => collect_H _ _
  dsimp only at e
  rw [l] at e
  exact ⟨e,τ.pool_min n _ _ c h κ B hc hh hk hn nb _ (fun _ => component_graph _ _ _)
    (localPlans_min Q a b τ n c h κ B nb)⟩

#print axioms theorem1_pool
#print axioms theorem10_pool
end DelayedInformation.Blocks

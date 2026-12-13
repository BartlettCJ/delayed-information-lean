import PooledPrices
import OperationalInterval

/-! The equality criterion with the actual optimum of each programme. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

section

variable {J Y : Type} [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
    {W : J → Type} [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    (Q : ∀ j, Source (W j)) (b : (∀ j, W j) → Y)


omit [∀ j, DecidableEq (W j)] in
theorem full_access :
    channels (independent Q) (collect (fun _ => id)) b = jointSet (independent Q) b := by
  ext p
  constructor
  · rintro ⟨V,k,K,h,_,e⟩
    exact ⟨V,k,K,h,e⟩
  rintro ⟨V,k,K,h,e⟩
  exact ⟨V,k,K,h,fun _ _ a => congrArg K a,e⟩

end
variable {ι : Type} [Fintype ι] [LinearOrder ι]
    {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {W : ∀ i, J i → Type} [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    [∀ i j, Nonempty (W i j)]
    {Y : ι → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (Q : ∀ i j, Source (W i j))
    (b : ∀ i, (∀ j, W i j) → Y i)
variable {T : ℕ} (τ : Clock ι T)
variable (n : ι → ℕ) (c h κ B : ℕ → ℝ)


theorem theorem10_threshold (hn : ∀ i, 0 < n i) (nb : ∀ t, 0 ≤ B t) (hc : ∀ t, 0 ≤ c t)
    (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t)
    (pos : ∀ t < T, 0 < c t) :
    let a := fun (i : ι) (j : J i) => @id (W i j)
    let M := τ.pool n (fun i => componentH (Q i) (a i)) c h κ B hc hh hk
    let k := Clock.need n (fun i => componentH (Q i) (a i)) (fun i => F (Q i) (b i))
    sInf (localPlans Q a b τ n c h κ B) = sInf (combinedPlans τ n c h κ B Q a b) ↔
      ∃ z q, Ledger.Opt M k z q ∧ ∀ i,
        ¬((∑ j, H (Q i j) (part (b i) j)) < z.1 i ∧ z.1 i < ∑ j, H (Q i j) (row (b i) j)) := by
  intro a M k
  let j := fun i => Ledger.deterministic (Q i) (b i) (n i) (hn i)
  let r := fun z : Clock.Front n (fun i => componentH (Q i) (a i)) => z.1
  obtain ⟨⟨x,q,u,e⟩,⟨y,s,v,d⟩⟩ := theorem10_pool Q a b τ n c h κ B hn nb hc hh hk
  have l (i) : channels (independent (Q i)) (collect (a i)) (b i) =
      jointSet (independent (Q i)) (b i) := full_access _ _
  have g (i) : allowed (Q i) (b i) (access (a i)) = productPoints (Q i) (b i) :=
    free_points _ _
  simp only [l,g] at u v d e
  have hr (z) (_ : M.live z) (i) : 0 ≤ r z i := (Clock.rates n _ hn z i).1
  rw [← d,← e]
  exact Ledger.theorem10_criterion M j r hr u v pos

#print axioms theorem10_threshold
end DelayedInformation.Blocks

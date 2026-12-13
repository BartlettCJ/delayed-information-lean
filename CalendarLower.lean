import Projection

/-! Finite joint converse for the ordinary calendar. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ω X Y : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
variable (P : ∀ i, Source (Ω i)) (x : ∀ i, Ω i → X i) (y : ∀ i, Ω i → Y i)
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
variable (g : (∀ i, Ω i) → A) (f : (∀ i, Ω i) → D)
variable {T : ℕ} (τ : Clock ι T)
variable (n : ι → ℕ) (c h κ B : ℕ → ℝ)
variable (m : ℕ)
variable {Z : ℕ → Type} [∀ t, Fintype (Z t)] [∀ t, DecidableEq (Z t)]
  (S : ∀ t, (∀ i, Block (m*n i) (Ω i)) → Z t)

variable (run : legalBank (τ.input (copies x (fun i => m*n i)))
    (τ.output (copies y (fun i => m*n i))) S T (fun t => m*B t))

include run in
theorem theorem1_lower (hm : 0 < m) (nb : ∀ t, 0 ≤ B t)
    (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t) :
    ∃ z ∈ τ.ordinary P x y n c h κ B, ∀ ceil, m*z ≤
      machineCost (independent (sampleLaws P (fun i => m*n i)))
        (τ.input (copies x (fun i => m*n i))) (τ.output (copies y (fun i => m*n i)))
        S T c h κ ceil := by
  let N := fun i => m * n i
  apply lower_from_points (sampleLaws P N) (copies x N) (copies y N) τ S n c h κ B m
    run hm nb hc hh hk
  · exact fun i => (repeat_entropy (P i) (x i) (N i)).trans (count_mul _ _ _)
  intro i
  obtain ⟨p,hp,u,l⟩ := extract_channel P x y τ N S run i
  have b : p.2 ≤ p.1 := by
    obtain ⟨_,_,K,h,_,rfl⟩ := hp
    exact (dataProcessing _ _ _ h).1
  rw [show (N i : ℝ)*p.1 = m*(n i*p.1) from count_mul _ _ _] at u
  rw [show (N i : ℝ)*p.2 = m*(n i*p.2) from count_mul _ _ _] at l
  exact ⟨p,hp,b,u,l⟩

#print axioms theorem1_lower
end DelayedInformation.Blocks

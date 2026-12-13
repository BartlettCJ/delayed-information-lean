import BaseScale

/-! Real schedules in channel form. Each point is a rate and relevance.
The final live amount is n times the rate and the deposit is n times
their difference. No finite state alphabets enter the real programme. -/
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
namespace Clock

def plans (n : ι → ℕ) (H₀ : ι → ℝ) (A : ι → Set Point) (c h κ B : ℕ → ℝ) : Set ℝ :=
  {z | ∃ p : ι → Point, (∀ i, p i ∈ A i) ∧
    ∃ w : ∀ i, Window (n i * (p i).1) (n i * H₀ i) (n i * ((p i).1 - (p i).2)),
      (∀ i, (w i).T = T ∧ (w i).a = τ.a i ∧ (w i).d = τ.d i) ∧
      (∀ t, t ≤ T → ∑ i, (w i).V t ≤ B t) ∧
      (∑ i, scheduleCost (w i) c h κ) = z}

def ordinary := τ.plans n (fun i => H (P i) (x i))
    (fun i => channels (P i) (x i) (y i)) c h κ B

end Clock
end DelayedInformation.Blocks

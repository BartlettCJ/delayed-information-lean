import RealPlans

/-! Reduction of any legal machine with per-job rate and relevance witnesses
to a feasible scale-one plan. The point sets may differ between jobs. -/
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
variable {Z : ℕ → Type} [∀ t, Fintype (Z t)] [∀ t, DecidableEq (Z t)]
  (S : ∀ t, (∀ i, Ω i) → Z t)
variable (n : ι → ℕ) (c h κ B : ℕ → ℝ)

variable (m : ℕ) (run : legalBank (τ.input x) (τ.output y) S T (fun t => m*B t))

include run in
theorem lower_from_points (hm : 0 < m) (nb : ∀ t, 0 ≤ B t)
    (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t)
    (H₀ : ι → ℝ) (A : ι → Set Point) (entropy : ∀ i, H (P i) (x i) = m*(n i*H₀ i))
    (point : ∀ i, ∃ p ∈ A i, p.2 ≤ p.1 ∧ m*(n i*p.1) = τ.live P S i (τ.d i) ∧
      delta P y (S (τ.d i)) i ≤ m*(n i*p.2)) :
    ∃ z ∈ τ.plans n H₀ A c h κ B, ∀ ceil, m*z ≤
      machineCost (independent P) (τ.input x) (τ.output y) S T c h κ ceil := by
  choose p mem e eq le using point
  let k := fun i => (m:ℝ) * (n i * ((p i).1 - (p i).2))
  have nn (i) : 0 ≤ k i :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (e i)))
  have l (i) : k i ≤ τ.live P S i (τ.d i) - delta P y (S (τ.d i)) i := by
    unfold k
    rw [mul_sub,mul_sub,eq]
    exact sub_le_sub_left (le i) _
  have nb' (t) := mul_nonneg (Nat.cast_nonneg m) (nb t)
  obtain ⟨q,v,u⟩ := τ.adjust P x y S run k nb' nn l c h κ hc hh hk
  let W := τ.splitWindow P x y S k q run nn v
  let w := fun i => (W i).base hm (eq i).symm (entropy i)
    (show k i = m*(n i*((p i).1-(p i).2)) from rfl)
  refine ⟨∑ i, scheduleCost (w i) c h κ,⟨p,mem,w,fun _ => ⟨rfl,rfl,rfl⟩,?_,rfl⟩,?_⟩
  · intro t h
    change (∑ i, (W i).V t / m) ≤ B t
    rw [← Finset.sum_div,div_le_iff₀' (by positivity)]
    exact τ.split_fit P x y S run k q nn v nb' t h
  intro ceil
  rw [mul_sum]
  apply le_trans _ (u ceil)
  rw [← τ.split_cost P x y S run k q nn v]
  exact le_of_eq (sum_congr rfl fun i _ => Window.base_cost (W i) hm _ _ _ c h κ)

#print axioms lower_from_points
end DelayedInformation.Blocks

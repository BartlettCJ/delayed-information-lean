import LocalCandidate

/-! Combine the local bounds and compare two first-order coefficients. -/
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

variable (p : ι → Point)
  (w : ∀ i, Window (n i * (p i).1) (n i * componentH (Q i) (a i))
    (n i * ((p i).1 - (p i).2)))
  (C : ι → ℝ)

theorem local_comparison (m : ℕ) (hm : 0 < m) (nb : ∀ t, 0 ≤ B t)
    (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t)
    (sync : ∀ i, (w i).T = T ∧ (w i).a = τ.a i ∧ (w i).d = τ.d i)
    (fit : ∀ t, t ≤ T → ∑ i, (w i).V t ≤ B t)
    (mem : ∀ i, p i ∈ componentSet (Q i) (a i) (b i))
    (best : ∀ z ∈ localPlans Q a b τ n c h κ B, (∑ i, scheduleCost (w i) c h κ) ≤ z)
    (codes : localCodeBound Q a b n p C) (ceil : Bool) :
    let V := ∑ i, scheduleCost (w i) c h κ
    IsLeast (localPlans Q a b τ n c h κ B) V ∧
    ∃ L, IsLeast (localMachines Q a b τ n c h κ B m ceil) L ∧
      m*V ≤ L ∧ L ≤ m*V + √(m:ℝ)*localCoefficient Q a n c h p w C := by
  intro V
  obtain ⟨z,hz,l,hv,u⟩ := theorem10_lower Q a b τ n c h κ B m hm nb hc hh hk ceil
  obtain ⟨z',hz',u'⟩ := local_candidate Q a b τ n c h κ B p w C m hm
    hc hh hk sync fit codes ceil
  exact ⟨⟨⟨p,mem,w,sync,fit,rfl⟩,fun _ => best _⟩,z,hz,
    (mul_le_mul_of_nonneg_left (best l hv) (Nat.cast_nonneg _)).trans u,(hz.2 hz').trans u'⟩

theorem price_gap {F G C D J L : ℝ} {m : ℕ}
    (joint : m*F ≤ J ∧ J ≤ m*F + √(m:ℝ)*C)
    (loc : m*G ≤ L ∧ L ≤ m*G + √(m:ℝ)*D) :
    |(L-J) - m*(G-F)| ≤ √(m:ℝ)*max C D := by
  have h := sqrt_nonneg (m:ℝ)
  rw [abs_le]
  constructor
  · linarith only [joint.2,loc.1,mul_le_mul_of_nonneg_left (le_max_left C D) h]
  linarith only [joint.1,loc.2,mul_le_mul_of_nonneg_left (le_max_right C D) h]

#print axioms local_comparison
#print axioms price_gap
end DelayedInformation.Blocks

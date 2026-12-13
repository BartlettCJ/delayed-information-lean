import Market

/-! For a separate machine the live chain terms are ordinary local
entropies and ordinary local relevance. -/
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

section
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (m : ∀ i, Ω i → V i)

omit [∀ i, DecidableEq (Ω i)] in
theorem factor_delta (eq : ∀ u v, g u = g v ↔ ∀ i, m i (u i) = m i (v i)) (i : ι) :
    delta P y g i = H (P i) (m i) - cond (P i) (m i) (y i) := by
  rw [← collect_delta P y m i]
  apply le_antisymm
  · exact delta_le _ _ _ _ i (fun u v e _ => (eq u v).mpr (fun j => congrFun e j))
  exact delta_le _ _ _ _ i (fun u v e _ => funext ((eq u v).mp e))

theorem factor_live (eq : ∀ u v, g u = g v ↔ ∀ i, m i (u i) = m i (v i)) (i : ι) :
    delta P (complete Ω) g i = H (P i) (m i) := by
  rw [factor_delta P _ g m eq i,
    cond_of_function _ (m i) (complete Ω i) (fun _ _ e => congrArg (m i) e),sub_zero]
end

abbrev Gate (W : Type) := (V : Type) → (W → V) → Prop

variable {T : ℕ} (τ : Clock ι T)
variable {Z : ℕ → Type} [∀ t, Fintype (Z t)] [∀ t, DecidableEq (Z t)]
  (S : ∀ t, (∀ i, Ω i) → Z t)
variable (n : ι → ℕ) (c h κ B : ℕ → ℝ)

variable (G : ∀ i, Gate (Ω i)) (A₀ : ι → Set Point) (m : ℕ)
namespace Clock

def permitted {Z : ℕ → Type} (S : ∀ t, (∀ i, Ω i) → Z t) :=
  ∃ (V : ι → ℕ → Type) (_ : ∀ i t, Fintype (V i t)) (s : ∀ i t, Ω i → V i t),
    (∀ i t, t < T → updates (s i t) (s i (t+1)) (mask (τ.a i) t (x i)) (mask (τ.d i) t (y i))) ∧
    (∀ t, t ≤ T → ∀ u v, S t u = S t v ↔ ∀ i, s i t (u i) = s i t (v i)) ∧
    ∀ i t, t ≤ τ.d i → G i _ (s i t)

def localPrices (ceil : Bool) : Set ℝ :=
  {z | ∃ (Z : ℕ → Type) (_ : ∀ t, Fintype (Z t)) (_ : ∀ t, DecidableEq (Z t))
    (S : ∀ t, (∀ i, Ω i) → Z t),
    legalBank (τ.input x) (τ.output y) S T (fun t => m*B t) ∧
    τ.permitted x y G S ∧
    machineCost (independent P) (τ.input x) (τ.output y) S T c h κ ceil = z}

theorem local_bound (H₀ : ι → ℝ) (hm : 0 < m) (nb : ∀ t, 0 ≤ B t)
    (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t)
    (entropy : ∀ i, H (P i) (x i) = m*(n i*H₀ i))
    (code : ∀ i (V : Type) [Fintype V] [DecidableEq V] (u : Ω i → V),
      G i V u → ∃ p ∈ A₀ i, p.2 ≤ p.1 ∧ m*(n i*p.1) = H (P i) u ∧
        H (P i) u - cond (P i) u (y i) ≤ m*(n i*p.2))
    (ceil : Bool) {z : ℝ} (hz : z ∈ τ.localPrices P x y c h κ B G m ceil) :
    ∃ v ∈ τ.plans n H₀ A₀ c h κ B, m*v ≤ z := by
  classical
  obtain ⟨_,_,_,S,run,⟨V,_,s,_,eq,ok⟩,rfl⟩ := hz
  have q (i) : ∃ p ∈ A₀ i, p.2 ≤ p.1 ∧ m*(n i*p.1) = τ.live P S i (τ.d i) ∧
      delta P y (S (τ.d i)) i ≤ m*(n i*p.2) := by
    have e := eq (τ.d i) (τ.valid i).le
    let u := fun j => s j (τ.d i)
    rw [live,if_pos le_rfl,factor_live P _ u e i,factor_delta P y _ u e i]
    exact code i _ _ (ok i _ le_rfl)
  obtain ⟨v,hv,l⟩ := lower_from_points P x y τ S n c h κ B m run hm nb hc hh hk H₀ A₀ entropy q
  exact ⟨v,hv,l ceil⟩
end Clock
end DelayedInformation.Blocks

import FiniteCosts
import CalendarLower

/-! Operational minima over all finite joint and separate machines. A
separate state has the same fibres as the tuple of causal local states. -/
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
namespace Clock

def factors {Z : ℕ → Type} (S : ∀ t, (∀ i, Ω i) → Z t) :=
  ∃ (V : ι → ℕ → Type) (_ : ∀ i t, Fintype (V i t)) (s : ∀ i t, Ω i → V i t),
    (∀ i t, t < T → updates (s i t) (s i (t+1)) (mask (τ.a i) t (x i)) (mask (τ.d i) t (y i))) ∧
    ∀ t, t ≤ T → ∀ u v, S t u = S t v ↔ ∀ i, s i t (u i) = s i t (v i)

variable (c h κ B : ℕ → ℝ)

def prices (sep ceil : Bool) : Set ℝ :=
  {z | ∃ (Z : ℕ → Type) (_ : ∀ t, Fintype (Z t)) (_ : ∀ t, DecidableEq (Z t))
    (S : ∀ t, (∀ i, Ω i) → Z t),
    legalBank (τ.input x) (τ.output y) S T B ∧
    (sep = true → τ.factors x y S) ∧
    machineCost (independent P) (τ.input x) (τ.output y) S T c h κ ceil = z}

theorem least_price (sep ceil : Bool) : ∃ z, IsLeast (τ.prices P x y c h κ B sep ceil) z := by
  apply minimum_bill (independent P) T c h κ ceil
  · let s := fun (_ : ℕ) (_ : ∀ i, Ω i) => ()
    refine ⟨_,fun _ => Unit,inferInstance,inferInstance,s,?_,?_,rfl⟩
    · refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ _ _ _ => rfl,fun t _ => ?_⟩
      exact (card_le_univ _).trans ((le_of_eq (Fintype.card_unit)).trans (states_pos _))
    exact fun _ => ⟨fun _ _ => Unit,inferInstance,fun _ _ _ => (),
      fun _ _ _ _ _ _ _ _ => rfl,by simp [s]⟩
  rintro _ ⟨_,_,_,S,_,_,rfl⟩
  exact bill_exists _ _ _ S _ _ _ _ _

omit [∀ i, DecidableEq (Ω i)] in
theorem prices_subset (ceil : Bool) :
    τ.prices P x y c h κ B true ceil ⊆ τ.prices P x y c h κ B false ceil := by
  rintro _ ⟨Z,f,d,S,r,_,e⟩
  exact ⟨Z,f,d,S,r,by simp,e⟩

end Clock
end DelayedInformation.Blocks

import LocalBound
import CalendarLimit

/-! One family of nested codes per job suffices for the local calendar.
The component condition stops at the observation. -/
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

variable (G : ∀ i, Gate (Ω i)) (m : ℕ)
variable {r s k : ι → ℝ} (w : ∀ i, Window (r i) (s i) (k i))
variable {D L Q : ι → ℝ}

def gateCodes {W E F : Type} [Fintype W] [Fintype F] [DecidableEq F]
    (P : Source W) (x : W → E) (y : W → F) (gate : Gate W) (r s k D L Q : ℝ) :=
  ∃ (A : Type) (_ : Fintype A) (R : Source A) (f : A → Nested x r s k),
    DesignBounds P x y r s k D L Q R f ∧
    ∀ a v, r ≤ v → v ≤ s → gate _ ((f a).live v)

omit [∀ i, DecidableEq (Ω i)] in
theorem local_realise (dates : ∀ i, (w i).T = T ∧ (w i).a = τ.a i ∧ (w i).d = τ.d i)
    (fit : ∀ t, t ≤ T → ∑ i, (w i).V t ≤ m*B t)
    (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t)
    (zero : ∀ i (v : ℝ), G i _ (fun _ => (⟨0,states_pos v⟩ : Reg v)))
    (hs : ∀ i, s i = H (P i) (x i))
    (codes : ∀ i, gateCodes (P i) (x i) (y i) (G i) (r i) (s i) (k i) (D i) (L i) (Q i))
    (ceil : Bool) :
    ∃ z ∈ τ.localPrices P x y c h κ B G m ceil,
      z ≤ (∑ i, scheduleCost (w i) c h κ) + ∑ i, errorBill (w i) c h (D i) (L i) (Q i) := by
  have e (i) : ∃ g : Nested (x i) (r i) (s i) (k i),
      chargedCost (w i) c h κ (P i) (y i) g ≤ scheduleCost (w i) c h κ +
        errorBill (w i) c h (D i) (L i) (Q i) ∧
      ∀ t, t ≤ τ.d i → G i _ (jobState (w i) g t) := by
    obtain ⟨_,_,R,f,b,u⟩ := codes i
    obtain ⟨d,l⟩ := fixed_cost R (P i) (y i) (w i) c h κ f (hs i) hc hh hk b
    refine ⟨f d,l,fun t ht => ?_⟩
    rw [← (dates i).2.2] at ht
    rw [jobState,if_pos ht]
    split
    · exact zero _ _
    rename_i a
    exact u d _ ((w i).live t (not_le.mp a) ht).1 ((w i).live t (not_le.mp a) ht).2
  choose g l u using e
  have a : τ.input x = arrivals x w := by
    funext t z i
    simp only [Clock.input,arrivals,collect,(dates _).2.1]
  have d : τ.output y = ports y w := by
    funext t z i
    simp only [Clock.output,ports,collect,(dates _).2.2]
  let S := bank x w g
  have sync := fun i => (dates i).1
  refine ⟨machineCost (independent P) (arrivals x w) (ports y w) S T c h κ ceil,
    ⟨_,inferInstance,inferInstance,S,?_,?_,by rw [a,d]⟩,?_⟩
  · rw [a,d]
    exact bank_legal x y w T _ g sync fit
  · refine ⟨fun i t => Reg ((w i).V t),inferInstance,
      fun i t => jobState (w i) (g i) t,?_,fun _ _ _ _ => funext_iff,u⟩
    intro i t _
    rw [← (dates i).2.1,← (dates i).2.2]
    exact path_causal _ _ _ _
  rw [← sum_add_distrib]
  exact (bank_cost P x y w c h κ T g sync hk ceil).trans (sum_le_sum fun i _ => l i)

#print axioms local_realise
end DelayedInformation.Blocks

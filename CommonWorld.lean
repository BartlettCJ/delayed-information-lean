import Transport
import Buying
import LocalBound

/-! Joint and componentwise minima on the very same array law. -/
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

omit [∀ i, DecidableEq (Ω i)] in
theorem joint_all (ceil : Bool) :
    τ.prices P x y c h κ B false ceil =
    allCosts (independent P) (τ.input x) (τ.output y) T c h κ B ceil := by
  ext z
  constructor
  · rintro ⟨Z,k,d,S,v,_,e⟩
    exact ⟨Z,k,d,S,v,e⟩
  rintro ⟨Z,k,d,S,v,e⟩
  exact ⟨Z,k,d,S,v,by simp,e⟩

section
variable {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {W E : ∀ i, J i → Type} [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    [∀ i j, Fintype (E i j)] [∀ i j, DecidableEq (E i j)]
    {F : ι → Type} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (Q : ∀ i j, Source (W i j)) (a : ∀ i j, W i j → E i j)
    (b : ∀ i, (∀ j, W i j) → F i)

def combinedPlans := τ.ordinary (fun i => independent (Q i)) (fun i => collect (a i))
  b n c h κ B

def combinedPrices (m : ℕ) (ceil : Bool) :=
  τ.prices (fun i => independent (blocks (Q i) (m*n i)))
    (fun i => productInputs (a i) (m*n i)) (fun i => observe (m*n i) (b i))
    c h κ (fun t => m*B t) false ceil

omit [∀ i j, DecidableEq (W i j)] in
theorem common_prices (m : ℕ) (ceil : Bool) :
    τ.sampled (fun i => independent (Q i)) (fun i => collect (a i)) b n c h κ B m false ceil =
      combinedPrices τ n c h κ B Q a b m ceil := by
  unfold Clock.sampled combinedPrices
  rw [joint_all,joint_all]
  let e := Equiv.piCongrRight (fun i => transposeX (m*n i) (W i))
  refine same_costs _ _ e ?_ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · intro z
    apply prod_congr rfl
    intro i _
    change (∏ j, ∏ k, (Q i j).p (z i j k)) = ∏ k, ∏ j, (Q i j).p (z i j k)
    exact prod_comm
  · intro t u v
    rw [funext_iff,funext_iff]
    apply forall_congr'
    intro i
    by_cases d : t = τ.a i
    · simp only [Clock.input,collect,mask,d,if_true,Option.some.injEq]
      exact (transposeX (m*n i) (E i)).injective.eq_iff.symm
    simp [Clock.input,collect,mask,d]
  exact fun _ _ _ => Iff.rfl

omit [∀ i j, DecidableEq (W i j)] in
theorem local_subset (m : ℕ) (ceil : Bool) :
    localMachines Q a b τ n c h κ B m ceil ⊆ combinedPrices τ n c h κ B Q a b m ceil := by
  rintro _ ⟨Z,k,d,S,v,_,e⟩
  exact ⟨Z,k,d,S,v,by simp,e⟩

#print axioms common_prices
end
end DelayedInformation.Blocks

import Buying

/-! Finite comparison of the two attained machine optima with the
real optimum, for either support charge. -/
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
variable {U : ι → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  (K : ∀ i, Ω i → U i → ℝ)
  (w : ∀ i, Window (n i * rate (P i) (K i)) (n i * H (P i) (x i))
    (n i * (rate (P i) (K i) - value (P i) (y i) (K i))))

def finiteError (m : ℕ) :=
  let N := fun i => m*n i
  let D := fun i => allowance (√(N i:ℝ)*spread (P i) (K i))
  let L := fun i => prefixError (D i) (√(N i:ℝ)*√(variance (P i) (x i)))
  let Q := fun i => prefixError (D i) (√(N i:ℝ)*remSpread (P i) (K i) (y i))
  ∑ i, errorBill (w i) c h (D i) (L i) (Q i)

theorem theorem1 (m : ℕ) (hm : 0 < m) (nb : ∀ t, 0 ≤ B t)
    (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t)
    (sync : ∀ i, (w i).T = T ∧ (w i).a = τ.a i ∧ (w i).d = τ.d i)
    (fit : ∀ t, t ≤ T → ∑ i, (w i).V t ≤ B t)
    (st : ∀ i, Stoch (K i)) (read : ∀ i a b, x i a = x i b → K i a = K i b)
    (best : ∀ z ∈ τ.ordinary P x y n c h κ B, (∑ i, scheduleCost (w i) c h κ) ≤ z)
    (ceil : Bool) :
    let V := ∑ i, scheduleCost (w i) c h κ
    IsLeast (τ.ordinary P x y n c h κ B) V ∧
    ∃ J L, IsLeast (τ.sampled P x y n c h κ B m false ceil) J ∧
      IsLeast (τ.sampled P x y n c h κ B m true ceil) L ∧
      m*V ≤ J ∧ J ≤ L ∧ L ≤ m*V + finiteError P x y n c h K w m := by
  intro V
  have opt : IsLeast (τ.ordinary P x y n c h κ B) V :=
    ⟨⟨fun i => pt (P i) (y i) (K i),fun i => ⟨_,_,_,st i,read i,rfl⟩,
      w,sync,fit,rfl⟩,fun _ => best _⟩
  let N := fun i => m * n i
  have ex (sep : Bool) : ∃ J, IsLeast (τ.sampled P x y n c h κ B m sep ceil) J :=
    τ.least_price (sampleLaws P N) (copies x N) (copies y N) _ _ _ _ sep ceil
  obtain ⟨J,u⟩ := ex false
  obtain ⟨L,v⟩ := ex true
  refine ⟨opt,J,L,u,v,?_,u.2 (τ.prices_subset _ _ _ _ _ _ _ _ v.1),?_⟩
  · obtain ⟨Z,_,_,S,hS,_,rfl⟩ := u.1
    obtain ⟨z,hz,l⟩ := theorem1_lower P x y τ n c h κ B m S hS hm nb hc hh hk
    exact (mul_le_mul_of_nonneg_left (best z hz) (Nat.cast_nonneg m)).trans (l ceil)
  have b (i) := admissible_rate (P i) (x i) (y i) (K i) (st i) (read i)
  obtain ⟨g,a,l⟩ := theorem1_upper P x y K n m w c h κ T B
    (fun i => (sync i).1) fit hc hh hk st read (fun i => (b i).1) (fun i => (b i).2)
  have h := τ.nested_price (sampleLaws P N) (copies x N) (copies y N) c h κ
    (fun t => m*B t) (atScale P x y K n m w) (fun i => (sync i).2) g a ceil
  exact (v.2 h).trans (l ceil)

#print axioms theorem1
end DelayedInformation.Blocks

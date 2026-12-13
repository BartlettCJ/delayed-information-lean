import Comparison

/-! An explicit coefficient independent of the scale m. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

section
variable {r s k : ℝ} (w : Window r s k) (c h : ℕ → ℝ)
    {D L Q D' L' Q' a : ℝ}

theorem bill_scale (hc : ∀ t, 0 ≤ c t) (d : D ≤ a*D') (l : L ≤ a*L') (q : Q ≤ a*Q') :
    errorBill w c h D L Q ≤ a * errorBill w c h D' L' Q' := by
  have p (t : ℕ) : atCut w L Q t ≤ a * atCut w L' Q' t := by
    unfold atCut
    split_ifs <;> first | exact l | exact q | simp
  unfold errorBill
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  split
  · rw [mul_left_comm a, mul_add a]
    exact mul_le_mul_of_nonneg_left (add_le_add d (p _)) (hc _)
  rw [mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (p _) (le_max_right _ _)

theorem rough_scale (m n : ℕ) (hm : 0 < m) (σ u : ℝ) :
    let D := allowance (√(↑(m*n):ℝ)*σ)
    let d := 5*log 2 + √(n:ℝ)*σ
    D ≤ √(m:ℝ)*d ∧ prefixError D (√(↑(m*n):ℝ)*u) ≤
      √(m:ℝ)*prefixError d (√(n:ℝ)*u) := by
  have l : 1 ≤ √(m:ℝ) := by
    simpa using sqrt_le_sqrt (show (1:ℝ) ≤ m by exact_mod_cast hm)
  have p := mul_le_mul_of_nonneg_right l log2_pos.le
  simp only [prefixError,Nat.cast_mul,sqrt_mul (Nat.cast_nonneg m)]
  have e := min_le_left (5*log 2 + √(m:ℝ)*√(n:ℝ)*σ)
    (3*log 2 + (√(m:ℝ)*√(n:ℝ)*σ)/2 + log (3+(√(m:ℝ)*√(n:ℝ)*σ)/(2*log 2)))
  unfold allowance
  constructor <;> linarith only [p,l,e]
end

variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ω X Y : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
variable (P : ∀ i, Source (Ω i)) (x : ∀ i, Ω i → X i) (y : ∀ i, Ω i → Y i)
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
variable (g : (∀ i, Ω i) → A) (f : (∀ i, Ω i) → D)
variable (n : ι → ℕ) (c h κ B : ℕ → ℝ)
variable {U : ι → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  (K : ∀ i, Ω i → U i → ℝ)
  (w : ∀ i, Window (n i * rate (P i) (K i)) (n i * H (P i) (x i))
    (n i * (rate (P i) (K i) - value (P i) (y i) (K i))))

def coefficient :=
  let D := fun i => 5*log 2 + √(n i:ℝ)*spread (P i) (K i)
  let L := fun i => prefixError (D i) (√(n i:ℝ)*√(variance (P i) (x i)))
  let Q := fun i => prefixError (D i) (√(n i:ℝ)*remSpread (P i) (K i) (y i))
  ∑ i, errorBill (w i) c h (D i) (L i) (Q i)

omit [LinearOrder ι] [∀ i, DecidableEq (Ω i)] [∀ i, DecidableEq (U i)] in
theorem finiteError_sqrt (m : ℕ) (hm : 0 < m) (hc : ∀ t, 0 ≤ c t) :
    finiteError P x y n c h K w m ≤ √(m:ℝ)*coefficient P x y n c h K w := by
  unfold coefficient finiteError
  dsimp only
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have u := rough_scale m (n i) hm (spread (P i) (K i))
  exact bill_scale _ _ _ hc (u 0).1 (u _).2 (u _).2

#print axioms finiteError_sqrt
end DelayedInformation.Blocks

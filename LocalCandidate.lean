import LocalRealise

/-! Uniform reduction of the local upper bound to a single job, with
no schedule, prices or capacities in the coding hypothesis. -/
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

def localCodeBound :=
  ∀ i (m : ℕ), 0 < m →
    gateCodes (independent (blocks (Q i) (m*n i))) (productInputs (a i) (m*n i))
      (observe (m*n i) (b i)) (component (a i) (m*n i))
      (↑(m*n i)*(p i).1) (↑(m*n i)*componentH (Q i) (a i)) (↑(m*n i)*((p i).1-(p i).2))
      (√(m:ℝ)*C i) (√(m:ℝ)*C i) (√(m:ℝ)*C i)

def localCoefficient := ∑ i, errorBill (w i) c h (C i) (C i) (C i)

omit [∀ i j, DecidableEq (W i j)] in
theorem local_candidate (m : ℕ) (hm : 0 < m)
    (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t)
    (sync : ∀ i, (w i).T = T ∧ (w i).a = τ.a i ∧ (w i).d = τ.d i)
    (fit : ∀ t, t ≤ T → ∑ i, (w i).V t ≤ B t)
    (codes : localCodeBound Q a b n p C) (ceil : Bool) :
    ∃ z ∈ localMachines Q a b τ n c h κ B m ceil,
      z ≤ m*(∑ i, scheduleCost (w i) c h κ) + √(m:ℝ)*localCoefficient Q a n c h p w C := by
  let W := fun i => (w i).dilate m (count_mul m (n i) _) (count_mul m (n i) _) (count_mul m (n i) _)
  have l (t) (e : t ≤ T) : ∑ i, (W i).V t ≤ m*B t := by
    change ∑ i, (m:ℝ)*(w i).V t ≤ _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (fit t e) (Nat.cast_nonneg _)
  have eq (i) : (↑(m*n i):ℝ) * componentH (Q i) (a i) =
      H (independent (blocks (Q i) (m*n i))) (productInputs (a i) (m*n i)) := by
    rw [component_entropy,count_mul]
  have zero (i) (v : ℝ) : component (a i) (m*n i) (Reg v)
      (fun _ => ⟨0,states_pos v⟩) :=
    ⟨fun _ => Unit,inferInstance,fun _ _ => (),fun _ _ _ _ => rfl,fun _ _ => iff_of_true rfl rfl⟩
  obtain ⟨z,hz,u⟩ := local_realise (fun i => independent (blocks (Q i) (m*n i)))
    (fun i => productInputs (a i) (m*n i)) (fun i => observe (m*n i) (b i)) τ
    c h κ B (fun i => component (a i) (m*n i)) m W sync l hc hh hk zero eq
    (D := fun i => √(m:ℝ)*C i) (L := fun i => √(m:ℝ)*C i) (Q := fun i => √(m:ℝ)*C i)
    (fun i => codes i m hm) ceil
  refine ⟨z,hz,u.trans (add_le_add ?_ ?_)⟩
  · rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun i _ => Window.scaled_cost (w i) m _ _ _ c h κ)
  unfold localCoefficient
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  exact bill_scale (w i) c h hc le_rfl le_rfl le_rfl

#print axioms local_candidate
end DelayedInformation.Blocks

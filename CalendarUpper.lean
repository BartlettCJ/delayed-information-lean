import ScaleWindow

/-! Theorem 1, finite upper comparison at any split schedule and exact-rate
auxiliaries. Rates, capacities and the three allowances are in nats. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω X Y : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
variable (P : ∀ i, Source (Ω i)) (x : ∀ i, Ω i → X i) (y : ∀ i, Ω i → Y i)
variable [∀ i, DecidableEq (Ω i)] {U : ι → Type} [∀ i, Fintype (U i)]
    [∀ i, DecidableEq (U i)] (K : ∀ i, Ω i → U i → ℝ) (n : ι → ℕ)

def atScale (m : ℕ) (w : ∀ i, Window (n i * rate (P i) (K i)) (n i * H (P i) (x i))
    (n i * (rate (P i) (K i) - value (P i) (y i) (K i)))) :=
  fun i => (w i).dilate m (count_mul m (n i) _) (count_mul m (n i) _) (count_mul m (n i) _)

theorem theorem1_upper (m : ℕ)
    (w : ∀ i, Window (n i * rate (P i) (K i)) (n i * H (P i) (x i))
      (n i * (rate (P i) (K i) - value (P i) (y i) (K i))))
    (c h κ : ℕ → ℝ) (T : ℕ) (B : ℕ → ℝ)
    (sync : ∀ i, (w i).T = T) (fit : ∀ t, t ≤ T → ∑ i, (w i).V t ≤ B t)
    (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t)
    (st : ∀ i, Stoch (K i)) (read : ∀ i a b, x i a = x i b → K i a = K i b)
    (bound : ∀ i, rate (P i) (K i) ≤ H (P i) (x i))
    (post : ∀ i, rate (P i) (K i) - value (P i) (y i) (K i) ≤ H (P i) (x i)) :
    let N := fun i => m * n i
    let W := atScale P x y K n m w
    let XN := fun i => repeatMap (x i) (N i)
    let YN := fun i => repeatMap (y i) (N i)
    let D := fun i => allowance (√(N i:ℝ)*spread (P i) (K i))
    let L := fun i => prefixError (D i) (√(N i:ℝ)*√(variance (P i) (x i)))
    let Q := fun i => prefixError (D i) (√(N i:ℝ)*remSpread (P i) (K i) (y i))
    ∃ g : ∀ i, Nested (XN i) (N i * rate (P i) (K i)) (N i * H (P i) (x i))
          (N i * (rate (P i) (K i) - value (P i) (y i) (K i))),
      legalBank (arrivals XN W) (ports YN W) (bank XN W g) T (fun t => m*B t) ∧
      ∀ ceil, machineCost (independent fun i => iid (P i) (N i)) (arrivals XN W)
        (ports YN W) (bank XN W g) T c h κ ceil ≤ m * (∑ i, scheduleCost (w i) c h κ) +
          ∑ i, errorBill (w i) c h (D i) (L i) (Q i) := by
  intro N W XN YN D L Q
  have b (t : ℕ) (e : t ≤ T) : ∑ i, (W i).V t ≤ m*B t := by
    change ∑ i, (m:ℝ)*(w i).V t ≤ _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (fit t e) (Nat.cast_nonneg _)
  have u := calendar_realise (fun i => iid (P i) (N i)) XN YN W c h κ T
    (fun t => m*B t) sync b (fun i => (repeat_entropy (P i) (x i) (N i)).symm)
    hc hh hk (D := D) (L := L) (Q := Q)
    (fun i => iid_design (P i) (x i) (y i) (K i) (st i) (read i) (bound i) (post i) (N i))
  have e : ∑ i, scheduleCost (W i) c h κ = m * (∑ i, scheduleCost (w i) c h κ) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => Window.scaled_cost (w i) m _ _ _ c h κ
  rw [e] at u
  exact u

#print axioms theorem1_upper
end DelayedInformation.Blocks

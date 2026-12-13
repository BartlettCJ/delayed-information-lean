import RealPlans
import Calendar
import Portions

/-! Express the programme with a single pooled account. A live schedule
ends at each job's observation. Its zero residual windows charge precisely
the losses before the observations. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

namespace Clock
variable {ι : Type} [Fintype ι] [LinearOrder ι] {T : ℕ} (τ : Clock ι T)
    (n : ι → ℕ) (H₀ : ι → ℝ) (A : ι → Set Point) (c h κ B : ℕ → ℝ)
variable (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t)

abbrev Front (n : ι → ℕ) (H₀ : ι → ℝ) :=
  Σ R : ι → ℝ, ∀ i, Window (n i * R i) (n i * H₀ i) 0

def pool (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t) :
    Ledger.Calendar ι (Front n H₀) where
  T := T
  date := τ.d
  within := τ.valid
  c := c
  h t := h t + κ t
  hc t _ := hc t
  hh t _ := add_nonneg (hh t) (hk t)
  live z := ∀ i, (z.2 i).T = T ∧ (z.2 i).a = τ.a i ∧ (z.2 i).d = τ.d i
  base z := ∑ i, scheduleCost (z.2 i) c h κ
  room z t := B (t+1) - ∑ i, (z.2 i).V (t+1)

variable (z : Front n H₀) (k : ι → ℝ) (q : ℕ → ℝ)

theorem deposit_eq : τ.deposits k = Ledger.arrivals τ.d k := by
  ext t
  simp only [deposits,Ledger.arrivals,eq_comm]

theorem cost_split (w : ∀ i, Window (n i*z.1 i) (n i*H₀ i) (k i))
    (sw : ∀ i, (w i).T = T ∧ (w i).a = τ.a i ∧ (w i).d = τ.d i)
    (sz : ∀ i, (z.2 i).T = T ∧ (z.2 i).a = τ.a i ∧ (z.2 i).d = τ.d i)
    (eq : ∀ t ≤ T, ∑ i, (w i).V t = (∑ i, (z.2 i).V t) + q t) :
    (∑ i, scheduleCost (w i) c h κ) = (∑ i, scheduleCost (z.2 i) c h κ) +
      Ledger.cost T c (fun t => h t+κ t) (Ledger.arrivals τ.d k) q := by
  simp only [scheduleCost,(sw _).1,(sz _).1,Ledger.cost]
  rw [sum_comm, sum_comm (s := univ) (t := range T), ← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have l := mem_range.mp ht
  have e : (∑ i, if t = τ.d i then n i*z.1 i-k i else 0) =
      (∑ i, if t = τ.d i then n i*z.1 i-0 else 0) - Ledger.arrivals τ.d k t := by
    rw [Ledger.arrivals,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases b : t = τ.d i
    · simp [b]
    simp [b,Ne.symm b]
  simp only [scheduledLoss,(sw _).2.1,(sw _).2.2,(sz _).2.1,(sz _).2.2,
    sum_add_distrib,← mul_sum,sum_sub_distrib]
  rw [e,eq t l.le,eq (t+1) l,Ledger.cleared]
  ring

end Clock
end DelayedInformation.Blocks

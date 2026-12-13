import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The finite price estimate of Theorem 1 for a single job. Event t in this file
corresponds to date t+1 in the paper. Deficits are indexed by cuts 0,...,T.
At an observation b bounds the sum of the new deficit and retained relevance.
At a terminal observation set b=0. No probabilistic hypotheses are hidden here.
-/
open Finset
namespace DelayedInformation

theorem price_balance (T : ℕ) (c h δ : ℕ → ℝ) (h0 : δ 0 = 0) (hT : δ T = 0) :
    ∑ t ∈ range T, (c t * (δ (t+1) - δ t) - h t * δ (t+1)) =
    ∑ t ∈ range T, (c t - c (t+1) - h t) * δ (t+1) := by
  have cancel : ∑ t ∈ range T, (c (t+1) * δ (t+1) - c t * δ t) = 0 := by
    simpa [h0, hT] using (sum_range_sub (fun i => c i * δ i) T)
  conv_rhs => rw [← add_zero (∑ t ∈ range T, (c t - c (t+1) - h t) * δ (t+1)),
    ← cancel, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  ring

/-- Observation charges vanish elsewhere. The envelope for a live or
residual cut can be chosen separately for every event. -/
theorem price_bound (T : ℕ) (c h δ g z D b : ℕ → ℝ)
    (obs : ℕ → Prop) [DecidablePred obs]
    (h0 : δ 0 = 0) (hT : δ T = 0)
    (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t)
    (hd : ∀ t ∈ range T, 0 ≤ δ (t+1))
    (ha : ∀ t ∈ range T, obs t → g t ≤ D t ∧ δ (t+1) + z t ≤ b t)
    (hn : ∀ t ∈ range T, ¬obs t → δ (t+1) ≤ b t) :
    ∑ t ∈ range T, (c t * (δ (t+1) - δ t + (if obs t then g t + z t else 0))
        - h t * δ (t+1)) ≤
    ∑ t ∈ range T, (if obs t then c t * (D t + b t)
        else max (c t - c (t+1) - h t) 0 * b t) := by
  simp_rw [mul_add, add_sub_right_comm (c _ * (_ - _))]
  rw [sum_add_distrib, price_balance T c h δ h0 hT, ← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  by_cases ho : obs t
  · rw [if_pos ho, if_pos ho]
    obtain ⟨h1, h2⟩ := ha t ht ho
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (hc t)
    have h4 := mul_nonneg (add_nonneg (hc (t+1)) (hh t)) (hd t ht)
    linarith only [h3, h4]
  · rw [if_neg ho, if_neg ho, mul_zero, add_zero]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ 0) (hd t ht)).trans
      (mul_le_mul_of_nonneg_left (hn t ht ho) (le_max_right _ _))

#print axioms price_balance
#print axioms price_bound
end DelayedInformation

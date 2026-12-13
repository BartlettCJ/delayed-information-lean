import Deficits

/-! A deterministic causal machine meeting the finite schedule bound. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] {x : Ω → X} {r s k : ℝ}

variable {D : Type} [Fintype D] (R : Source D)

theorem avg_sums (n : ℕ) (f : D → ℕ → ℝ) :
    avg R (fun d => ∑ t ∈ range n, f d t) = ∑ t ∈ range n, avg R (fun d => f d t) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem select_design (g : D → ℝ) : ∃ d, g d ≤ avg R g := by
  letI : Nonempty D := by
    by_contra h
    haveI := not_nonempty_iff.mp h
    have e := R.total
    simp at e
  obtain ⟨d,_,e⟩ := exists_min_image univ g univ_nonempty
  exact ⟨d,(avg_const R (g d)).symm.le.trans (avg_le R (fun j => e j (mem_univ _)))⟩

variable (P : Source Ω) (y : Ω → Y) (w : Window r s k)
    (c h κ : ℕ → ℝ) (F : D → Nested x r s k)

theorem price_step (hs : s = H P x) (hk : ∀ t, 0 ≤ κ t) (t : ℕ) :
    avg R (fun d => c t * resetAt P y w (F d) t + h t * H P (jobState w (F d) (t+1)) +
      κ t * log (states (w.V (t+1)))) -
      (c t * scheduledLoss w t + (h t+κ t) * w.V (t+1)) ≤
    c t * (deficit w P R F (t+1) - deficit w P R F t +
      (if t = w.d then (r-k - meanGain w P y R F w.d) + meanGain w P y R F (t+1) else 0)) -
      h t * deficit w P R F (t+1) := by
  have l := mul_le_mul_of_nonneg_left (rounding (w.nn (t+1))).2 (hk t)
  by_cases e : t = w.d
  · subst t
    simp only [scheduledLoss,reset_formula P y w _ hs,avg_add,avg_const,avg_scale,
      avg_sub,if_true,meanGain,deficit]
    linarith only [l]
  simp only [scheduledLoss,reset_formula P y w _ hs,avg_add,avg_const,avg_scale,
    avg_sub,if_neg e,deficit]
  linarith only [l]

variable {D₀ L Q : ℝ}

theorem fixed_cost (hs : s = H P x) (hc : ∀ t, 0 ≤ c t)
    (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t)
    (design : DesignBounds P x y r s k D₀ L Q R F) :
    ∃ d : D, chargedCost w c h κ P y (F d) ≤ scheduleCost w c h κ + errorBill w c h D₀ L Q := by
  obtain ⟨d,hd⟩ := select_design R (fun d => chargedCost w c h κ P y (F d))
  refine ⟨d,hd.trans ?_⟩
  apply sub_le_iff_le_add'.mp
  unfold chargedCost scheduleCost
  rw [avg_sums,← sum_sub_distrib]
  apply (sum_le_sum (fun t _ => price_step R P y w c h κ F hs hk t)).trans
  apply price_bound w.T c h (deficit w P R F) (fun _ => r-k - meanGain w P y R F w.d)
    (fun t => meanGain w P y R F (t+1)) (fun _ => D₀) (atCut w L Q) (fun t => t = w.d)
    (zero_cut w P R F 0 (w.idle _ (Nat.zero_le _))) (zero_cut w P R F _ w.finish)
    hc hh (fun t _ => deficit_pos w P R F _)
  · intro t _ e
    subst t
    have b : r-k-D₀ ≤ meanGain w P y R F w.d := by
      simp only [meanGain,last_live]
      exact design.gain
    exact ⟨by linarith only [b],after_estimate design _ le_rfl⟩
  · exact fun t _ e => not_port design t e

theorem Codes.realise (hs : s = H P x) (hc : ∀ t, 0 ≤ c t)
    (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t) (b : Codes P x y r s k D₀ L Q) :
    ∃ f : Nested x r s k,
      (∀ t, updates (jobState w f t) (jobState w f (t+1)) (mask w.a t x) (mask w.d t y)) ∧
      chargedCost w c h κ P y f ≤ scheduleCost w c h κ + errorBill w c h D₀ L Q := by
  obtain ⟨_,_,V,G,u⟩ := b
  obtain ⟨d,e⟩ := fixed_cost V P y w c h κ G hs hc hh hk u
  exact ⟨G d,path_causal w (G d) y,e⟩

#print axioms Codes.realise
end DelayedInformation.Blocks

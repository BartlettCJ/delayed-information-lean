import GatePost
import LocalMinimum

/-! Select one deterministic product index while preserving the live
entropy and controlling all residual cuts through an absolute deviation. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {X Y M D U J : Type} [Fintype X] [Fintype M] [Fintype D] [Fintype Y]
  [DecidableEq M] [DecidableEq D] [DecidableEq Y] [Fintype U] [DecidableEq U]
  [Fintype J] [DecidableEq J]
variable (P : Source X) (y : X → Y)

def mismatch (m : X → M) (k : ℝ) := avg P (fun u => |ci P m y u - k|)

theorem mismatch_eq (m : X → M) (k : ℝ) :
    mismatch P y m k = cond P m y - k + 2*plus P (fun u => k-ci P m y u) := by
  have e (u) : |ci P m y u - k| = (ci P m y u - k) + 2 * max (k-ci P m y u) 0 := by
    rcases le_total k (ci P m y u) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring
    rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring
  unfold mismatch plus
  simp_rw [e]
  rw [avg_add,avg_scale,avg_sub,avg_const,ci_avg]

theorem mismatch_bounds (m : X → M) (k : ℝ) :
    cond P m y - k ≤ mismatch P y m k ∧
    plus P (fun u => k-ci P m y u) ≤ mismatch P y m k := by
  constructor
  · simpa only [avg_sub,avg_const,ci_avg,mismatch] using
      (avg_le P (fun u => le_abs_self (ci P m y u - k)))
  exact avg_le P fun u => max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)

variable [DecidableEq X] (W : Source D) (m : X × D → M)
    (K : X → U → ℝ) (f : X → D → U) (j : X × D → J)

theorem select_index (law : ∀ x, mass W (f x) = K x)
    (dec : ∀ a b, m a = m b → j a = j b → a.2 = b.2 → simulated f a = simulated f b) :
    ∃ d, rate P K - H P (fun x => m (x,d)) +
      mismatch P y (fun x => m (x,d)) (rate P K-value P y K) ≤
        3 * H (cross P W) j + remSpread P K y + 2 := by
  let k := rate P K - value P y K
  let R := cross P W
  have gain := decode_cond R (firstY y) m j Prod.snd (simulated f) dec
  rw [simulated_cond P W K f law] at gain
  have sw := swap_cond R m (firstY y) Prod.snd
  rw [design_free] at sw
  have t := residual_excess R (firstY id) Prod.snd m j (firstY y) (simulated f)
    (fun _ _ h e => congrArg m (Prod.ext h e)) (fun _ _ h e => congrArg j (Prod.ext h e))
    dec (le_refl k)
  change plus R (fun z => k - ci R m (firstY y &ₘ Prod.snd) z) ≤
    |k - avg R (remInfo P y W f)| + deviation R (remInfo P y W f)
      (avg R (remInfo P y W f))/2 + H R j + 1 at t
  rw [rem_deviation P K y W f law,rem_mean P K y W f law,
    show rate P K - value P y K = k from rfl,sub_self,abs_zero] at t
  have tail : avg W (fun d => plus P (fun x => k - ci P (fun u => m (u,d)) y x)) =
      plus R (fun z => k - ci R m (firstY y &ₘ Prod.snd) z) := by
    unfold R plus
    rw [avg_cross]
    simp_rw [with_seed_info]
    simp only [avg,mul_sum,firstY]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  let cost := fun d => rate P K - H P (fun x => m (x,d)) + mismatch P y (fun x => m (x,d)) k
  obtain ⟨d,h⟩ := select_design W cost
  refine ⟨d,h.trans ?_⟩
  unfold cost
  simp only [mismatch_eq,avg_add,avg_sub,avg_scale,avg_const]
  rw [tail,← with_seed_entropy P W m]
  have e := with_seed_cond P W m (firstY y)
  change cond R m (firstY y &ₘ Prod.snd) = avg W (fun d => cond P (fun u => m (u,d)) y) at e
  rw [← e]
  unfold k value at *
  linarith only [gain,t,sw]

#print axioms select_index
end DelayedInformation.Blocks

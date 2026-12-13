import SplitCost
import CalendarUpper

/-! Return a real window at scale m to scale one. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

namespace Window
variable {r s k r' s' k' : ℝ} (w : Window r s k) {m : ℕ}

def base (hm : 0 < m) (er : r = m*r') (es : s = m*s') (ek : k = m*k') :
    Window r' s' k' where
  T := w.T
  a := w.a
  d := w.d
  V t := w.V t / m
  dates := w.dates
  valid := w.valid
  nn t := div_nonneg (w.nn t) (Nat.cast_nonneg _)
  idle t h := by rw [w.idle _ h,zero_div]
  finish := by rw [w.finish,zero_div]
  last := by rw [w.last,er,mul_div_cancel_left₀ _ (by positivity)]
  live t a b := by
    rw [le_div_iff₀' (by positivity),div_le_iff₀' (by positivity)]
    exact ⟨er.symm.le.trans (w.live _ a b).1,(w.live _ a b).2.trans es.le⟩
  after t h := (div_le_iff₀' (by positivity)).mpr ((w.after _ h).trans ek.le)
  falling t a b := div_le_div_of_nonneg_right (w.falling _ a b) (Nat.cast_nonneg _)

variable (hm : 0 < m) (er : r = m*r') (es : s = m*s') (ek : k = m*k')

theorem base_cost (c h κ : ℕ → ℝ) :
    m * scheduleCost (w.base hm er es ek) c h κ = scheduleCost w c h κ := by
  simp only [scheduleCost,base,scheduledLoss,mul_sum]
  apply sum_congr rfl
  intro t _
  subst r s k
  have u : (m:ℝ) ≠ 0 := by positivity
  split_ifs <;> field_simp <;> ring_nf <;> simp

end Window
end DelayedInformation.Blocks

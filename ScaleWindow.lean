import Bank

/-! Dilate a real schedule before taking whole bits. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

namespace Window
variable {r s k r' s' k' : ℝ} (w : Window r s k) (m : ℕ)
    (er : r' = m*r) (es : s' = m*s) (ek : k' = m*k)

def dilate (er : r' = m*r) (es : s' = m*s) (ek : k' = m*k) : Window r' s' k' where
  T := w.T
  a := w.a
  d := w.d
  V t := m*w.V t
  dates := w.dates
  valid := w.valid
  nn t := mul_nonneg (Nat.cast_nonneg m) (w.nn t)
  idle t h := by rw [w.idle _ h,mul_zero]
  finish := by rw [w.finish,mul_zero]
  last := by rw [w.last,er]
  live t a b := by
    rw [er,es]
    exact ⟨mul_le_mul_of_nonneg_left (w.live _ a b).1 (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left (w.live _ a b).2 (Nat.cast_nonneg _)⟩
  after t h := by rw [ek]; exact mul_le_mul_of_nonneg_left (w.after _ h) (Nat.cast_nonneg _)
  falling t a b := mul_le_mul_of_nonneg_left (w.falling _ a b) (Nat.cast_nonneg _)

theorem scaled_cost (c h κ : ℕ → ℝ) :
    scheduleCost (w.dilate m er es ek) c h κ = m * scheduleCost w c h κ := by
  simp only [scheduleCost,dilate,scheduledLoss,mul_sum]
  apply sum_congr rfl
  intro t _
  subst r' s' k'
  split_ifs <;> ring

theorem same_error (c h : ℕ → ℝ) (D L Q : ℝ) :
    errorBill (w.dilate m er es ek) c h D L Q = errorBill w c h D L Q := rfl

end Window

theorem count_mul (m n : ℕ) (z : ℝ) : (↑(m*n) : ℝ)*z = m*(n*z) := by
  rw [Nat.cast_mul,mul_assoc]
end DelayedInformation.Blocks

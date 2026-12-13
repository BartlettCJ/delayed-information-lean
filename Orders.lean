import Savings
import Growth

/-! The two endpoint dichotomies of Theorem 11. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]
variable (P : ∀ i, Source (X i)) (f : (∀ i, X i) → Y)

omit [Nonempty ι] [∀ i, Nonempty (X i)] [DecidableEq ι] in
theorem total_nn (t : ∀ i, X i → X i) : 0 ≤ totalH P t :=
  sum_nonneg fun _ _ => H_nn _ _

theorem lower_order (h : totalH P (part f) < H (independent P) f) :
    EndpointOrder P (part f) (saving P f (totalH P (part f))) := by
  let r := totalH P (part f)
  obtain ⟨C,q,hc,hq,hu,est⟩ := below_entropy _ _ h 0
  obtain ⟨a,ha,cmp⟩ := lowerEndpoint P f
  apply order_of_comparison _ _ _ (K := a * log 2 + C) ha (saving_nn _ _ _)
  intro n
  let b := states (n*r)
  have hb : 1 ≤ b := states_pos _
  have hr : 0 ≤ r := total_nn P _
  obtain ⟨l,u⟩ := rounding (mul_nonneg (Nat.cast_nonneg n) hr)
  have e : log b - J P f n b ≤ C :=
    (est n b hb (by rw [add_zero]; exact u)).trans
      (mul_le_of_le_one_right hc.le (pow_le_one₀ hq.le hu.le))
  have c : a * (log b - n*r + atBudget P (part f) n) ≤ log b - V P f n b ∧
      log b - V P f n b ≤ log b - n*r + atBudget P (part f) n := cmp n b hb
  change (n:ℝ)*r - log 2 ≤ log b at l
  change log b ≤ n*r at u
  change _ ≤ J P f n b - V P f n b ∧ J P f n b - V P f n b ≤ _
  constructor
  · linarith only [c.1,e,mul_le_mul_of_nonneg_left l ha.le]
  · linarith only [c.2,u,(joint_ceiling P f n b hb).1]

theorem upper_order (h : H (independent P) f < totalH P (row f)) :
    EndpointOrder P (row f) (saving P f (totalH P (row f))) := by
  let r := totalH P (row f)
  obtain ⟨C,q,hc,hq,hu,est⟩ := above_entropy _ _ h (log 2)
  obtain ⟨d,hd,cmp⟩ := upperEndpoint P f
  apply order_of_comparison _ _ _ (K := C) hd (saving_nn _ _ _)
  intro n
  let b := states (n*r)
  have hb : 1 ≤ b := states_pos _
  have hr : 0 ≤ r := total_nn P _
  have e := (est n b hb (rounding (mul_nonneg (Nat.cast_nonneg n) hr)).1).trans
    (mul_le_of_le_one_right hc.le (pow_le_one₀ hq.le hu.le))
  rw [repeat_entropy] at e
  change n * H (independent P) f - J P f n b ≤ C at e
  have z := cmp n b hb
  dsimp only at z
  rw [output_entropy] at z
  have c : d * atBudget P (row f) n ≤ n * H (independent P) f - V P f n b ∧
      n * H (independent P) f - V P f n b ≤ atBudget P (row f) n := z
  change _ ≤ J P f n b - V P f n b ∧ J P f n b - V P f n b ≤ _
  constructor
  · linarith only [c.1,e]
  · linarith only [c.2,(joint_ceiling P f n b hb).2]

theorem theorem11_orders (h : low (independent P) f < high (independent P) f) :
    EndpointOrder P (part f) (saving P f (low (independent P) f)) ∧
    EndpointOrder P (row f) (saving P f (high (independent P) f)) := by
  have e := interior _ _ h
  rw [low,high,label_entropy,label_entropy] at e ⊢
  exact ⟨lower_order P f e.1,upper_order P f e.2⟩

#print axioms theorem11_orders
end DelayedInformation.Blocks

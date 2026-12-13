import FixedMachine
import Sharing

/-! Product states with independent jobs, including the actual support charge. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω X Y : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
variable (P : ∀ i, Source (Ω i)) (x : ∀ i, Ω i → X i) (y : ∀ i, Ω i → Y i)

variable {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

theorem product_loss (a : ∀ i, Ω i → A i) (b : ∀ i, Ω i → B i) :
    eventLoss (independent P) (collect a) (collect b) (collect x) (collect y) =
    ∑ i, eventLoss (P i) (a i) (b i) (x i) (y i) := by
  unfold eventLoss cond
  rw [sameH _ _ (collect fun i => (a i &ₘ x i) &ₘ (b i &ₘ y i)) (by
        intro u v
        simp only [collect,pair,Prod.mk.injEq,funext_iff,forall_and]),
      sameH _ (collect b &ₘ collect y) (collect fun i => b i &ₘ y i) (by
        intro u v
        simp only [collect,pair,Prod.mk.injEq,funext_iff,forall_and]),
      collect_H,collect_H,sum_sub_distrib]

omit [Fintype ι] in
theorem product_limit (v : ι → ℝ) (nn : ∀ i, 0 ≤ v i) (s : Finset ι) :
    ∏ i ∈ s, states (v i) ≤ states (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simp [states,bits]
  | @insert i s h ih =>
    rw [prod_insert h,sum_insert h]
    exact (Nat.mul_le_mul_left _ ih).trans
      (states_mul (nn _) (sum_nonneg (fun _ _ => nn _)) le_rfl)

theorem alphabet (v : ι → ℝ) (nn : ∀ i, 0 ≤ v i) {b : ℝ} (fit : ∑ i, v i ≤ b) :
    Fintype.card (∀ i, Reg (v i)) ≤ states b := by
  rw [Fintype.card_pi]
  simp only [Reg,Fintype.card_fin]
  apply (product_limit v nn univ).trans
  have e := states_mul (a := ∑ i, v i) (b := 0) (c := b)
    (sum_nonneg fun _ _ => nn _) le_rfl (by simpa using fit)
  simpa [states,bits] using e

theorem log_alphabet (v : ι → ℝ) :
    log (Fintype.card (∀ i, Reg (v i))) = ∑ i, log (states (v i)) := by
  rw [Fintype.card_pi]
  simp only [Reg,Fintype.card_fin,Nat.cast_prod]
  rw [log_prod]; exact fun i _ => Nat.cast_ne_zero.mpr (Nat.ne_of_gt (states_pos (v i)))

section
variable {W Z : Type} [Fintype W] [Fintype Z] [DecidableEq Z]

def reach (f : W → Z) := (univ.image f).card

def rent (ceil : Bool) (f : W → Z) : ℝ :=
  if ceil then (⌈log (reach f)/log 2⌉₊ : ℝ) * log 2 else log (reach f)

omit [Fintype Z] in
theorem rent_bound [Nonempty W] (f : W → Z) {n : ℕ} (h : reach f ≤ 2^n) (ceil : Bool) :
    rent ceil f ≤ log ((2^n : ℕ) : ℝ) := by
  have p : 0 < reach f := card_pos.mpr (univ_nonempty.image f)
  have l := log_le_log (Nat.cast_pos.mpr p) (Nat.cast_le.mpr h)
  have eq : log ((2^n : ℕ) : ℝ) = n * log 2 := by rw [Nat.cast_pow,log_pow]; norm_num
  cases ceil
  · exact l
  rw [rent,if_pos rfl,eq]
  rw [eq] at l
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.ceil_le.mpr
    ((div_le_iff₀ log2_pos).mpr l))) log2_pos.le
end

#print axioms product_loss
end DelayedInformation.Blocks

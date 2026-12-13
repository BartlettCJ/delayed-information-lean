import Windows

/-! Equality of the split and pooled objectives. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ω X Y : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
variable (P : ∀ i, Source (Ω i)) (x : ∀ i, Ω i → X i) (y : ∀ i, Ω i → Y i)
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
variable (g : (∀ i, Ω i) → A) (f : (∀ i, Ω i) → D)
variable {T : ℕ} (τ : Clock ι T)
namespace Clock

variable {Z : ℕ → Type} [∀ t, Fintype (Z t)] [∀ t, DecidableEq (Z t)]
  (S : ∀ t, (∀ i, Ω i) → Z t) {B : ℕ → ℝ}

variable (run : legalBank (τ.input x) (τ.output y) S T B)
variable (k : ι → ℝ) (q : ℕ → ℝ)
variable (nn : ∀ i, 0 ≤ k i) (v : Ledger.Valid T (τ.room P S B) (τ.deposits k) q)

omit [∀ i, DecidableEq (Ω i)] in
theorem input_entropy (t : ℕ) : H (independent P) (τ.input x t) =
    ∑ i, if t = τ.a i then H (P i) (x i) else 0 := by
  rw [input,collect_H]
  apply sum_congr rfl
  intro i _
  by_cases e : t = τ.a i
  · rw [if_pos e]
    apply sameH
    simp [mask,e]
  rw [if_neg e,sameH _ _ (fun _ => ()) (by simp [mask,e]),entropy_const]

theorem live_loss (t : ℕ) : τ.discarded P x S (complete Ω) t =
    (∑ i, τ.live P S i t) - τ.incoming P (complete Ω) S t + H (independent P) (τ.input x t) -
    (∑ i, τ.live P S i (t+1)) := by
  rw [incoming_eq,discarded,live_sum,live_sum]
  unfold conditioned
  ring

include nn v run

theorem split_loss (t : ℕ) (ht : t < T) :
    (∑ i, scheduledLoss (τ.splitWindow P x y S k q run nn v i) t) =
    τ.discarded P x S (complete Ω) t + Ledger.cleared (τ.deposits k) q t := by
  have u : (∑ i, if t = τ.d i then τ.live P S i (τ.d i) - k i else 0) =
      τ.incoming P (complete Ω) S t - τ.deposits k t := by
    rw [incoming,deposits,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases e : t = τ.d i
    · subst t; simp [live]
    simp [e]
  simp only [scheduledLoss,sum_sub_distrib,sum_add_distrib,τ.sum_width P x y S run k q nn v _ ht.le,
    τ.sum_width P x y S run k q nn v _ (show t+1 ≤ T from ht)]
  rw [live_loss,input_entropy,Ledger.cleared]
  simp only [splitWindow,u]
  ring

theorem split_cost (c h κ : ℕ → ℝ) :
    (∑ i, scheduleCost (τ.splitWindow P x y S k q run nn v i) c h κ) =
    τ.projected P x S c h κ (τ.deposits k) q := by
  unfold scheduleCost projected
  simp only [show ∀ i, (τ.splitWindow P x y S k q run nn v i).T = T from fun i => rfl]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [sum_add_distrib,← mul_sum,← mul_sum,τ.split_loss P x y S run k q nn v t (mem_range.mp ht),
    τ.sum_width P x y S run k q nn v (t+1) (mem_range.mp ht)]

#print axioms split_cost
end Clock
end DelayedInformation.Blocks

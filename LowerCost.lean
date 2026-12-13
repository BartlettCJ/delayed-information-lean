import Extraction

/-! Replacing each admission by any smaller nonnegative one preserves feasibility. -/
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

def deposits (t : ℕ) := ∑ i, if t = τ.d i then k i else 0

theorem deposits_nn (nn : ∀ i, 0 ≤ k i) (t : ℕ) : 0 ≤ τ.deposits k t :=
  sum_nonneg fun i _ => ite_nonneg (nn i) le_rfl

theorem deposits_le (l : ∀ i, k i ≤ τ.live P S i (τ.d i) - delta P y (S (τ.d i)) i)
    (t : ℕ) : τ.deposits k t ≤ τ.admitted P y S t := by
  rw [admitted,incoming,incoming,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  by_cases e : t = τ.d i
  · subst t
    simpa [live] using l i
  simp [e]

include run in
theorem adjust (nb : ∀ t, 0 ≤ B t) (nn : ∀ i, 0 ≤ k i)
    (l : ∀ i, k i ≤ τ.live P S i (τ.d i) - delta P y (S (τ.d i)) i)
    (c h κ : ℕ → ℝ) (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t) :
    ∃ q, Ledger.Valid T (τ.room P S B) (τ.deposits k) q ∧
    ∀ ceil, τ.projected P x S c h κ (τ.deposits k) q ≤
      machineCost (independent P) (τ.input x) (τ.output y) S T c h κ ceil := by
  obtain ⟨v,e,r⟩ := Ledger.shrink (τ.valid_stock P x y S run nb)
    (τ.deposits_le P y S k l) (τ.deposits_nn k nn)
  refine ⟨_,v,fun ceil => le_trans ?_ (τ.projected_bound P x y S run c h κ hc hh hk ceil)⟩
  apply sum_le_sum
  intro t ht
  have a := mem_range.mp ht
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (r t a)) (hc t))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (e _ a)) (add_nonneg (hh t) (hk t)))

#print axioms adjust
end Clock
end DelayedInformation.Blocks

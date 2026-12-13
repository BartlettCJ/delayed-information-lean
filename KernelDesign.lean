import DesignLift

/-! The three exact error allowances in the general finite construction. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω X Y U : Type} [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
variable (P : Source Ω) (x : Ω → X) (y : Ω → Y) (K : Ω → U → ℝ)

def prefixError (D σ : ℝ) := D + 2*log 2 + 1 + σ/2

theorem kernel_design (hk : Stoch K) (blind : ∀ a b, x a = x b → K a = K b)
    (fit : rate P K ≤ H P x) (le : rate P K - value P y K ≤ H P x) :
    let r := rate P K
    let D₀ := allowance (spread P K)
    Codes P x y r (H P x) (r-value P y K) D₀ (prefixError D₀ √(variance P x))
      (prefixError D₀ (remSpread P K y)) := by
  obtain ⟨D,iD,dD,W,f,i,h⟩ := lemma2 P K hk
  let r := rate P K
  let s := H P x
  let k := r - value P y K
  let m := stored P K f i
  let j := discarded f i (register P K)
  let Z := cross P W
  have read (a b : Ω × D) (he : x a.1 = x b.1) (e : a.2 = b.2) : m a = m b := by
    apply Fin.ext
    simp only [m,stored,kept,simulated,e,h.localRows a.1 b.1 (blind _ _ he)]
  have a : ∀ z w : Ω × D, firstY id z = firstY id w → z.2 = w.2 → m z = m w :=
    fun z w e => read z w (congrArg x e)
  have b : ∀ z w : Ω × D, firstY id z = firstY id w → z.2 = w.2 → j z = j w :=
    fun z w e e' => congrArg j (Prod.ext e e')
  apply lift_design P x y W m fit le read
  · intro v lo hi
    letI : Nonempty (Fin (register P K)) := ⟨⟨0,states_pos _⟩⟩
    have u := extra_bits h.nonneg lo
    have fit' : ((bits v - bits r : ℕ):ℝ)*log 2 + log (Fintype.card (Reg r)) ≤
        cond Z (firstY x) Prod.snd := by
      rw [design_free, Fintype.card_fin]
      exact u.2.trans hi
    have l := live_prefix Z (firstY x) Prod.snd m
      ((Nat.sub_le (bits v) (bits r)).trans (bits_mono hi)) read fit' u.1 h.live
    rw [first_deviation] at l
    exact l
  · have g := relevance_bound P W K f i h.law h.injective (states_pos (rate P K)) y
    change value P y K ≤ cond Z m Prod.snd - cond Z m (firstY y &ₘ Prod.snd) + H Z j at g
    change r - k - _ ≤ cond Z m Prod.snd - cond Z m (firstY y &ₘ Prod.snd)
    have u : H Z j ≤ allowance (spread P K) := h.discardedEntropy
    unfold k
    linarith only [g,u]
  · intro v lo hi
    have l := after_prefix Z (firstY id) Prod.snd m j (firstY y) (simulated f)
      (bits_mono (hi.trans le)) a b (decode_rank f i h.injective (states_pos _))
      ((bit_width lo).2.trans hi) (bit_width lo).1 h.discardedEntropy
    change v - (|k-avg Z (remInfo P y W f)| + _ + _ + _ +
      deviation Z (remInfo P y W f) (avg Z (remInfo P y W f))/2) ≤ _ at l
    rw [rem_deviation P K y W f h.law,rem_mean P K y W f h.law,
      show k = rate P K - value P y K from rfl,sub_self,abs_zero,zero_add] at l
    exact l

theorem iid_design (hk : Stoch K) (blind : ∀ a b, x a = x b → K a = K b)
    (fit : rate P K ≤ H P x) (le : rate P K - value P y K ≤ H P x) (n : ℕ) :
    let D₀ := allowance (√(n:ℝ)*spread P K)
    Codes (iid P n) (repeatMap x n) (repeatMap y n)
      (n*rate P K) (n*H P x) (n*(rate P K-value P y K))
      D₀ (prefixError D₀ (√(n:ℝ)*√(variance P x))) (prefixError D₀ (√(n:ℝ)*remSpread P K y)) := by
  have h (z w : Block n Ω) (e : repeatMap x n z = repeatMap x n w) :
      repeatK K n z = repeatK K n w := by
    funext u
    unfold repeatK together
    exact prod_congr rfl fun i _ => congrFun (blind _ _ (congrFun e i)) (u i)
  have l := kernel_design (iid P n) (repeatMap x n) (repeatMap y n) (repeatK K n)
    (repeat_stoch K n hk) h
  simp only [repeat_rate P K n hk,repeat_value P K n hk,repeat_entropy,repeat_spread P K n hk,
    visible_spread,repeat_remSpread P K y n hk,← mul_sub] at l
  exact l (mul_le_mul_of_nonneg_left fit (Nat.cast_nonneg n))
    (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n))

#print axioms iid_design
end DelayedInformation.Blocks

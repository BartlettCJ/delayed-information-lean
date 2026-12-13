import Spectrum
import RowBlocks

/-! Rounding and arbitrary separate allocations at the entropy budget. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

def bits (r : ℝ) := ⌊r / log 2⌋₊
def states (r : ℝ) : ℕ := 2 ^ bits r
theorem states_pos (r : ℝ) : 1 ≤ states r := by
  unfold states
  exact Nat.one_le_pow _ _ (by norm_num)

theorem log2_pos : (0:ℝ) < log 2 := log_pos (by norm_num)
theorem rounding {r : ℝ} (hr : 0 ≤ r) :
    r - log 2 ≤ log (states r) ∧ log (states r) ≤ r := by
  have h := log2_pos
  have a := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one (r / log 2))
  have b := (le_div_iff₀ h).mp (Nat.floor_le (div_nonneg hr h.le))
  unfold states bits
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  exact ⟨by linarith,b⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X T : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (T i)]
    [∀ i, DecidableEq (T i)]
variable (P : ∀ i, Source (X i)) (t : ∀ i, X i → T i)

def totalH := ∑ i, H (P i) (t i)

def rounded : Allocation ι (states (totalH P t)) where
  size i := states (H (P i) (t i))
  pos _ := states_pos _
  fits := by
    unfold states
    rw [prod_pow_eq_pow_sum]
    apply Nat.pow_le_pow_right (by norm_num)
    apply Nat.le_floor
    rw [Nat.cast_sum,totalH,DelayedInformation.sum_div]
    exact sum_le_sum fun i _ => Nat.floor_le (div_nonneg (H_nn _ _) log2_pos.le)

omit [DecidableEq ι] in
theorem sum_widths (d : Allocation ι (states (totalH P t))) :
    (∑ i, log (Fintype.card (Msg d i))) ≤ ∑ i, H (P i) (t i) := by
  simp only [Msg,Fintype.card_fin]
  have h : ∀ i, 0 < (d.size i:ℝ) := fun i => by exact_mod_cast d.pos i
  rw [← Real.log_prod univ (fun i => (d.size i:ℝ)) (fun i _ => (h i).ne')]
  apply le_trans _ (rounding (show 0 ≤ totalH P t from sum_nonneg fun i _ => H_nn _ _)).2
  apply log_le_log (prod_pos fun i _ => h i)
  exact_mod_cast d.fits

omit [DecidableEq ι] in
theorem allocation_upper :
    aggregate P t (states (totalH P t)) ≤ ∑ i, (tail (P i) (t i) (H (P i) (t i)) + 2*log 2) := by
  apply (aggregate_le P t (rounded P t)).trans
  apply sum_le_sum
  intro i _
  apply (packing_upper _ _ _).trans
  simp only [Msg,Fintype.card_fin,rounded]
  have h := (rounding (H_nn (P i) (t i))).1
  have u : max (H (P i) (t i) - log (states (H (P i) (t i)))) 0 ≤ log 2 :=
    max_le (by linarith) log2_pos.le
  linarith only [u,tail_shift (P i) (t i) (log (states (H (P i) (t i)))) (H (P i) (t i))]

theorem allocation_lower (i : ι) :
    tail (P i) (t i) (H (P i) (t i)) - 1 ≤ aggregate P t (states (totalH P t)) := by
  apply le_aggregate _ _ (states_pos _)
  intro d
  let h := fun j => H (P j) (t j)
  let b := fun j => log (Fintype.card (Msg d j))
  let u := fun j => loss (P j) (t j) (Msg d j)
  have e : max (b i - h i) 0 ≤ ∑ j ∈ univ.erase i, u j := by
    apply max_le _ (sum_nonneg fun _ _ => loss_nn _ _ _)
    have lt : (∑ j, b j) ≤ ∑ j, h j := sum_widths P t d
    rw [← add_sum_erase _ b (mem_univ i),← add_sum_erase _ h (mem_univ i)] at lt
    apply le_trans _ (sum_le_sum (s := univ.erase i) (fun j _ => loss_width (P j) (t j) (Msg d j)))
    rw [sum_sub_distrib]
    change b i - h i ≤ (∑ j ∈ univ.erase i, h j) - ∑ j ∈ univ.erase i, b j
    linarith
  have l : tail (P i) (t i) (b i) ≤ u i + 1 := packing_lower _ _ _
  change tail (P i) (t i) (h i) - 1 ≤ ∑ j, u j
  rw [← add_sum_erase _ u (mem_univ i)]
  linarith only [tail_shift (P i) (t i) (h i) (b i), l, e]

#print axioms allocation_lower
#print axioms allocation_upper
end DelayedInformation.Blocks

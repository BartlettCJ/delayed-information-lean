import AllocationBounds

/-! Exact integer bit splits below a total and rounded splits above it. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem fill (cap : ι → ℕ) (b : ℕ) (h : b ≤ ∑ i, cap i) :
    ∃ w : ι → ℕ, (∀ i, w i ≤ cap i) ∧ ∑ i, w i = b := by
  induction b with
  | zero => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  | succ b ih =>
    obtain ⟨w,hw,e⟩ := ih (by omega)
    have : ∃ j, w j < cap j := by
      by_contra! he
      have le := sum_le_sum (s:=univ) fun j _ => he j
      omega
    obtain ⟨j,hj⟩ := this
    refine ⟨fun i => w i + if j = i then 1 else 0,fun i => ?_,?_⟩
    · by_cases a : j = i
      · subst i
        simp only [if_true]; exact hj
      · simpa [a] using hw i
    · simp [sum_add_distrib,e]

def widths (w : ι → ℕ) {b : ℕ} (h : ∑ i, w i ≤ b) : Allocation ι (2^b) where
  size i := 2^w i
  pos _ := by positivity
  fits := by rw [prod_pow_eq_pow_sum]; exact Nat.pow_le_pow_right (by norm_num) h

omit [DecidableEq ι] in
theorem width_eq (w : ι → ℕ) {b : ℕ} (h : ∑ i, w i ≤ b) (i : ι) :
    log ((widths w h).size i) = (w i:ℝ)*log 2 := by
  simp only [widths,Nat.cast_pow,Nat.cast_ofNat,log_pow]

theorem low_split (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) {r : ℝ} (hr : 0 ≤ r) (he : ∑ i, v i = r) (n : ℕ) :
    ∃ d : Allocation ι (states (n*r)),
    (∑ i, log (d.size i)) = log (states (n*r)) ∧
    (∀ i, log (d.size i) ≤ n * v i + log 2) ∧ (∀ i, v i = 0 → d.size i = 1) := by
  let cap := fun i => ⌈(n:ℝ) * v i / log 2⌉₊
  have h : bits (n*r) ≤ ∑ i, cap i := by
    have z := Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hr) log2_pos.le)
    unfold bits
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply z.trans
    rw [← he,mul_sum,DelayedInformation.sum_div,Nat.cast_sum]
    exact sum_le_sum fun _ _ => Nat.le_ceil _
  obtain ⟨w,hw,e⟩ := fill cap _ h
  refine ⟨widths w e.le,?_,fun i => ?_,fun i hi => ?_⟩
  · simp only [width_eq,← sum_mul,← Nat.cast_sum,e,states,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  · rw [width_eq]
    have le : (w i:ℝ) ≤ ↑(cap i) := by exact_mod_cast hw i
    by_cases hp : 0 < (n:ℝ)*v i/log 2
    · have u := Nat.ceil_lt_add_one hp.le
      apply (mul_le_mul_of_nonneg_right (le.trans u.le) log2_pos.le).trans
      rw [add_mul,div_mul_cancel₀ _ log2_pos.ne',one_mul]
    · have hz := hw i
      have hc : cap i = 0 := Nat.ceil_eq_zero.mpr (le_of_not_gt hp)
      rw [hc] at hz
      have z : w i = 0 := by omega
      rw [z,Nat.cast_zero,zero_mul]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg n) (hv i)) log2_pos.le
  · have z := hw i
    simp [cap,hi] at z
    simp [widths,z]

omit [DecidableEq ι] in
theorem high_split (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) {r : ℝ}
    (he : ∑ i, v i = r) (n : ℕ) :
    ∃ d : Allocation ι (states (n*r)), ∀ i, n * v i - log 2 ≤ log (d.size i) := by
  let w := fun i => bits (n * v i)
  have h : ∑ i, w i ≤ bits (n*r) := by
    apply Nat.le_floor
    rw [← he,mul_sum,DelayedInformation.sum_div,Nat.cast_sum]
    exact sum_le_sum fun i _ => Nat.floor_le (div_nonneg
      (mul_nonneg (Nat.cast_nonneg n) (hv i)) log2_pos.le)
  exact ⟨widths w h,fun i => (rounding (mul_nonneg (Nat.cast_nonneg n) (hv i))).1⟩

#print axioms low_split
#print axioms high_split
end DelayedInformation.Blocks

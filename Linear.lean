import Depth

/-! Quantitative interior bound from the two finite endpoint inequalities.
The argument bypasses the general noisy-channel coding theorem. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

def LinearSaving (g : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c * (n:ℝ) ≤ g n

theorem linear_of_depth {g : ℕ → ℝ} {c K : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ, 1 ≤ n → c * n - K * √(n:ℝ) ≤ g n) : LinearSaving g := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((K/(c/2))^2)
  refine ⟨c/2,by positivity,m+1,fun n hn => ?_⟩
  have a : (K/(c/2))^2 ≤ (n:ℝ) := hm.le.trans (by exact_mod_cast show m ≤ n by omega)
  have b := (div_le_iff₀ (by positivity : 0 < c/2)).mp (le_sqrt_of_sq_le a)
  have x := mul_le_mul_of_nonneg_right b (sqrt_nonneg (n:ℝ))
  rw [mul_right_comm _ (c/2),← sq,sq_sqrt (Nat.cast_nonneg n)] at x
  linarith only [x,h n (by omega)]

theorem sublinear {g : ℕ → ℝ} {K : ℝ} (h : ∀ n : ℕ, 1 ≤ n → g n ≤ K*√(n:ℝ)) :
    ¬LinearSaving g := by
  rintro ⟨c,hc,N,u⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (((K+1)/c)^2)
  let n := m+N+1
  have a : ((K+1)/c)^2 ≤ (n:ℝ) := hm.le.trans (by exact_mod_cast show m ≤ n by unfold n; omega)
  have e := (div_le_iff₀ hc).mp (le_sqrt_of_sq_le a)
  have p : 0 < √(n:ℝ) := by unfold n; positivity
  have x := mul_le_mul_of_nonneg_right e p.le
  rw [mul_right_comm _ c,← sq,sq_sqrt (Nat.cast_nonneg n)] at x
  linarith only [p,x,u n (by unfold n; omega),h n (by unfold n; omega)]

theorem decay_sublinear {g : ℕ → ℝ} (h : Decays g) : ¬LinearSaving g := by
  obtain ⟨C,q,hc,hq,hu,b⟩ := h
  apply sublinear (K:=C)
  intro n hn
  exact (b n).2.trans (mul_le_mul_of_nonneg_left
    ((pow_le_one₀ hq.le hu.le).trans (one_le_sqrt.mpr (by exact_mod_cast hn))) hc.le)

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]
variable (P : ∀ i, Source (X i)) (f : (∀ i, X i) → Y)

theorem depth_lower :
    ∃ a d K : ℝ, 0 < a ∧ 0 < d ∧ 0 < K ∧ ∀ r : ℝ, 0 ≤ r → ∀ n : ℕ, 1 ≤ n →
    min (a * (r - totalH P (part f))) (d * (totalH P (row f) - r)) * n -
      K * √(n:ℝ) ≤ saving P f r n := by
  obtain ⟨a,d,ha,hd,cmp⟩ := theorem11_finite P f
  let w := variance (independent P) f
  have hw : 0 ≤ w := second_nn _ _
  have hp := log2_pos
  refine ⟨a,d,w+1+(a+1)*log 2,ha,hd,by positivity,?_⟩
  intro r hr n hn
  let B := states (n*r)
  let L := totalH P (part f)
  let U := totalH P (row f)
  let y := n * H (independent P) f
  have hb : 1 ≤ B := states_pos _
  have rt : 1 ≤ √(n:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hn)
  have j : min (log B) y - ((w+1)*√(n:ℝ) + log 2) ≤ J P f n B := joint_floor P f _ _ hn hb
  have b : (n:ℝ)*r-log 2 ≤ log B ∧ log B ≤ n*r :=
    rounding (mul_nonneg (Nat.cast_nonneg _) hr)
  let x := min (a*(r-L)) (d*(U-r))
  have k := mul_le_mul_of_nonneg_left rt (mul_nonneg (add_pos ha one_pos).le hp.le)
  change x * n - (w+1+(a+1)*log 2) * √(n:ℝ) ≤ J P f n B - V P f n B
  rcases le_total (log B) y with l|l
  · rw [min_eq_left l] at j
    let A := aggregate (blocks P n) (repeatLabel n (part f)) B
    have nn : 0 ≤ A := aggregate_nonneg _ _ _ hb
    have e : a * (log B - n*L + A) ≤ log B - V P f n B := (cmp n B hb).1.1
    have t : x * n ≤ (a*(r-L)) * n := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
    linarith only [e,k,t,j,mul_le_mul_of_nonneg_left b.1 ha.le,mul_nonneg ha.le nn]
  · rw [min_eq_right l] at j
    let A := aggregate (blocks P n) (repeatLabel n (row f)) B
    have u := min_width (blocks P n) (repeatLabel n (row f)) B hb
    rw [total_repeat] at u
    have uu : (n:ℝ)*U - (n:ℝ)*r ≤ A := (sub_le_sub_left b.2 _).trans u
    have e : d*A ≤ y - V P f n B := (cmp n B hb).2.1
    have t : x * n ≤ (d*(U-r)) * n := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
    linarith only [e,k,t,j,mul_le_mul_of_nonneg_left uu hd.le,mul_pos ha hp]

theorem linear_iff {r : ℝ} (hr : 0 ≤ r) :
    LinearSaving (saving P f r) ↔ totalH P (part f) < r ∧ r < totalH P (row f) := by
  constructor
  · intro g
    have h : ¬(r < totalH P (part f) ∨ totalH P (row f) < r) :=
      fun e => decay_sublinear (e.elim (below_low P f hr) (above_high P f)) g
    obtain ⟨l,u⟩ := not_or.mp h
    constructor
    · apply (le_of_not_gt l).lt_of_ne
      intro e
      apply sublinear (K := coeff P (part f)) _ g
      intro n hn
      simpa only [e,sub_self,mul_zero,zero_add] using near_low P f e.le n hn
    · apply (le_of_not_gt u).lt_of_ne
      intro e
      apply sublinear (K := coeff P (row f)) _ g
      intro n hn
      simpa only [← e,sub_self,mul_zero,zero_add] using near_high P f hr e.le n hn
  · rintro ⟨l,u⟩
    obtain ⟨a,d,K,ha,hd,_,b⟩ := depth_lower P f
    exact linear_of_depth (lt_min (mul_pos ha (sub_pos.mpr l)) (mul_pos hd (sub_pos.mpr u))) (b r hr)

theorem linear_iff_curves {r : ℝ} (hr : 0 ≤ r) :
    LinearSaving (saving P f r) ↔ G P f r < F P f r :=
  (linear_iff P f hr).trans (theorem9 P f hr).symm

#print axioms depth_lower
#print axioms linear_iff
#print axioms linear_iff_curves
end DelayedInformation.Blocks

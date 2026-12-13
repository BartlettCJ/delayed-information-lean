import AllocationBounds

/-! A logarithmic moment bound for a finite-valued zero-based integer.
The normalising sum is bounded by a finite telescoping argument. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

def powerTail (b : ℝ) (j : ℕ) := exp (-log ((j:ℝ)+1)/b)
def powerMass (b : ℝ) (j : ℕ) := powerTail b j / (j+1:ℝ)

theorem power_step {b : ℝ} (hb : 0 < b) (j : ℕ) :
    powerMass b (j+1) ≤ b * (powerTail b j - powerTail b (j+1)) := by
  let x := (j:ℝ)+1
  let y := ((j+1:ℕ):ℝ)+1
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have eq : y = x + 1 := by simp [x,y]
  have t := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at t
  have d : 1/y ≤ log y - log x := by
    have e : x/y + 1/y = 1 := by rw [← add_div,← eq,div_self hy.ne']
    linarith
  let z := (log y - log x)/b
  have u : 1/y ≤ b * (exp z - 1) := by
    have v := mul_le_mul_of_nonneg_left (add_one_le_exp z) hb.le
    have w : b*z = log y - log x := mul_div_cancel₀ _ hb.ne'
    linarith
  have e : exp z * powerTail b (j+1) = powerTail b j := by
    change exp z * exp (-log y/b) = exp (-log x/b)
    rw [← exp_add]
    unfold z
    congr 1
    ring
  have a := mul_le_mul_of_nonneg_right u (show 0 ≤ powerTail b (j+1) from (exp_pos _).le)
  rw [mul_assoc,sub_mul,e,one_mul] at a
  change powerTail b (j+1) / y ≤ _
  simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using a

theorem power_sum {b : ℝ} (hb : 0 < b) (N : ℕ) :
    ∑ j : Fin N, powerMass b j ≤ 1+b := by
  rw [Fin.sum_univ_eq_sum_range (powerMass b)]
  have h (n : ℕ) : ∑ j ∈ range (n+1), powerMass b j ≤ 1+b-b*powerTail b n := by
    induction n with
    | zero => simp [powerMass,powerTail]
    | succ n ih =>
      rw [sum_range_succ]
      linarith only [ih,power_step hb n]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ N))
    (fun j _ _ => by unfold powerMass powerTail; positivity))
  exact (h N).trans (sub_le_self _ (mul_nonneg hb.le (exp_pos _).le))

variable {Ω : Type} [Fintype Ω] (P : Source Ω) {N : ℕ} (j : Ω → Fin N)
def logMoment := ∑ x, P.p x * log ((j x).val + (1:ℝ))

theorem log_moment {b : ℝ} (hb : 0 < b) :
    H P j ≤ logMoment P j + logMoment P j / b + log (1+b) := by
  let q : Unit → Fin N → ℝ := fun _ i => powerMass b i / (1+b)
  have hq (i : Fin N) : 0 < q () i := by unfold q powerMass powerTail; positivity
  have norm : ∀ u, ∑ i, q u i ≤ 1 := by
    intro u
    unfold q
    rw [← DelayedInformation.sum_div]
    exact (div_le_one (by positivity)).mpr (power_sum hb _)
  have t := score_bound P j (fun _ => ()) q (fun _ i => (hq i).le) norm (fun _ => hq _)
  rw [cond_const] at t
  have eq (x : Ω) : -log (q () (j x)) =
      log ((j x).val + (1:ℝ)) + log ((j x).val + (1:ℝ))/b + log (1+b) := by
    simp only [q,powerMass,powerTail]
    rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),log_exp]
    ring
  simp_rw [eq,mul_add,← mul_div_assoc] at t
  simpa only [sum_add_distrib,← DelayedInformation.sum_div,← sum_mul,P.total,one_mul,logMoment] using t

def allowance (σ : ℝ) :=
  min (5*log 2 + σ) (3*log 2 + σ/2 + log (3+σ/(2*log 2)))

theorem both_bounds {σ : ℝ} (hs : 0 ≤ σ) (h : logMoment P j ≤ 2*log 2 + σ/2) :
    H P j ≤ allowance σ := by
  apply le_min
  · have a := log_moment P j one_pos
    rw [div_one,one_add_one_eq_two] at a
    linarith
  · let b := 2+σ/(2*log 2)
    have p := log2_pos
    have pb : 0 < b := by unfold b; positivity
    have a := log_moment P j pb
    have l : logMoment P j / b ≤ log 2 := by
      rw [div_le_iff₀ pb]
      apply h.trans
      unfold b
      rw [mul_add,← mul_div_assoc]
      have e : log 2 * σ / (2*log 2) = σ / 2 := by field_simp; ring
      rw [e,mul_comm]
    rw [show 1+b = 3+σ/(2*log 2) by unfold b; ring] at a
    linarith only [h,l,a]

#print axioms both_bounds
end DelayedInformation.Blocks

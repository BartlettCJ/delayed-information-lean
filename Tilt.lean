import AllocationBounds

/-! Exponential bound for the mean log penalty of a negative-drift
random walk. The additive slack is independent of the block length. -/
noncomputable section
open Finset Real Filter Topology
namespace DelayedInformation.Blocks

theorem soft_bound (x t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    log (1 + exp x) ≤ (1 + t⁻¹) * exp (t*x) := by
  rcases le_total x 0 with h|h
  · have e := exp_le_exp.mpr (show x ≤ t*x by nlinarith)
    have a := log_le_sub_one_of_pos (show 0 < 1 + exp x by positivity)
    rw [add_mul,one_mul]
    linarith only [a,e,show 0 ≤ t⁻¹ * exp (t*x) by positivity]
  · have e := add_one_le_exp x
    have a := log_le_log (show 0 < 1 + exp x by positivity)
      (show 1 + exp x ≤ 2 * exp x by linarith)
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at a
    have b : x ≤ t⁻¹ * exp (t*x) := by
      rw [le_inv_mul_iff₀ ht]
      linarith only [add_one_le_exp (t*x)]
    rw [add_mul,one_mul]
    linarith only [a,b,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num),
      add_one_le_exp (t*x),mul_nonneg ht.le h]

variable {Ω : Type} [Fintype Ω] (P : Source Ω) (z : Ω → ℝ)
def mgf (t : ℝ) := avg P (fun x => exp (t * z x))

theorem tilt (h : avg P z < 0) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < mgf P z t ∧ mgf P z t < 1 := by
  have hd : HasDerivAt (mgf P z) (avg P z) 0 := by
    apply HasDerivAt.sum (A := fun x t => P.p x * exp (t*z x))
    intro x _
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (z x)).exp.const_mul (P.p x))
  have h0 : mgf P z 0 = 1 := by simp [mgf,avg,P.total]
  have small := hd.tendsto_slope_zero_right.eventually (gt_mem_nhds h)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have lt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hu,hv⟩ := (pos.and (lt.and small)).exists
  refine ⟨t,ht,hu.le,?_,?_⟩
  · haveI : Nonempty Ω := by
      by_contra hemp
      letI : IsEmpty Ω := not_nonempty_iff.mp hemp
      have e := P.total
      simp at e
    exact sum_pos (fun x _ => mul_pos (P.pos x) (exp_pos _)) univ_nonempty
  · simp only [Set.mem_Iio,smul_eq_mul,zero_add,h0] at hv
    apply lt_of_not_ge
    intro e
    exact (not_lt_of_ge (mul_nonneg (inv_pos.mpr ht).le (sub_nonneg.mpr e))) hv

theorem iid_mgf (t : ℝ) (n : ℕ) :
    mgf (iid P n) (walk z univ) t = mgf P z t ^ n := by
  have h := Fintype.prod_sum (fun (_ : Fin n) x => P.p x * exp (t*z x))
  simp only [prod_const,card_univ,Fintype.card_fin] at h
  unfold mgf avg
  rw [h]
  apply sum_congr rfl
  intro x _
  simp only [walk,mul_sum,Real.exp_sum,prod_mul_distrib,iid,independent]

theorem log_walk (h : avg P z < 0) (k : ℝ) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ n : ℕ,
    avg (iid P n) (fun x => log (1 + exp (walk z univ x + k))) ≤ C * q^n := by
  obtain ⟨t,ht,hu,hq,hq'⟩ := tilt P z h
  refine ⟨(1 + t⁻¹)*exp (t*k),mgf P z t,by positivity,hq,hq',fun n => ?_⟩
  rw [← iid_mgf]
  unfold mgf
  rw [← avg_scale]
  apply avg_le
  intro x
  apply (soft_bound _ _ ht hu).trans
  rw [mul_add,exp_add]
  exact le_of_eq (by ring)

#print axioms log_walk
end DelayedInformation.Blocks

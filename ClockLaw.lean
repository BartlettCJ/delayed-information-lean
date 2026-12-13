import ClockBoxes

noncomputable section
open MeasureTheory Finset Real Filter Topology
namespace DelayedInformation.Clocks

theorem geometric (x s h : ℝ) (hx : 0 < x) (hs : 0 < s) (n : ℕ) :
    x/s * exp (-h*s) * (1 - exp (-h*s)^n) ≤
      ∑ k ∈ range n, (exp (h*x)-1) * exp (-h*s)^(k+1) := by
  let b := exp (-h*s)
  have p : 0 < b := exp_pos _
  have a : x/s * (1-b) ≤ exp (h*x)-1 := by
    have t : 1-b ≤ h*s := by unfold b; linarith only [add_one_le_exp (-h*s)]
    have e := mul_le_mul_of_nonneg_left t (div_pos hx hs).le
    rw [← mul_assoc,mul_right_comm,div_mul_cancel₀ _ hs.ne'] at e
    linarith only [e,add_one_le_exp (h*x)]
  have l (k : ℕ) : x/s*b*(b^k-b^(k+1)) ≤ (exp (h*x)-1) * b^(k+1) := by
    have w := mul_le_mul_of_nonneg_right a (pow_nonneg p.le (k+1))
    rw [pow_succ] at w ⊢
    linarith only [w]
  have t := sum_le_sum (s:=range n) fun k _ => l k
  rw [← mul_sum,show (∑ k ∈ range n, (b^k-b^(k+1))) = b^0-b^n by simpa only [neg_sub,← sum_neg_distrib] using congrArg Neg.neg (sum_range_sub (fun k => b^k) n),pow_zero] at t
  exact t

variable {U : Type} [Fintype U] [DecidableEq U]
variable (r : U → ℝ) (u : U)

theorem win_lower (hr : ∀ i, 0 ≤ r i) (hu : 0 < r u) :
    r u / ∑ j, r j ≤ volume.real (cube U ∩ win r u) := by
  let s := ∑ j, r j
  have hs : 0 < s := hu.trans_le (single_le_sum (fun i _ => hr i) (mem_univ u))
  have lower (h : ℝ) (hh : 0 < h) : r u / s * exp (-h*s) ≤ volume.real (cube U ∩ win r u) := by
    let b := exp (-h*s)
    have lt : b < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hh) hs)
    have lim : Tendsto (fun n : ℕ => r u / s * b * (1-b^n)) atTop (𝓝 (r u / s * b)) := by
      simpa using (tendsto_const_nhds (x:= r u / s * b)).mul
        ((tendsto_const_nhds (x:=(1:ℝ))).sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ b from (exp_pos _).le) lt))
    apply le_of_tendsto lim
    apply Eventually.of_forall
    intro n
    have sub := inside r u h hr hu hh
    have dis : Set.PairwiseDisjoint (↑(range n) : Set ℕ) (slab r u h) := by
      intro i _ j _ ne
      rcases lt_or_gt_of_ne ne with a|a
      · exact apart r u h hu hh a
      · exact (apart r u h hu hh a).symm
    have me (i) (_ : i ∈ range n) : MeasurableSet (slab r u h i) :=
      MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ioo)
    have l := measureReal_mono (μ:=volume) (show (⋃ i ∈ range n, slab r u h i) ⊆ cube U ∩ win r u
      from Set.iUnion₂_subset fun i _ => sub i) (cube_fin Set.inter_subset_left)
    rw [measureReal_biUnion_finset dis me (fun i _ =>
      cube_fin ((sub i).trans Set.inter_subset_left))] at l
    simp_rw [slab_vol _ _ _ hu hh] at l
    exact (geometric (r u) s h hu hs n).trans l
  have lim : Tendsto (fun h : ℝ => r u / s * exp (-h*s)) (𝓝[>] 0) (𝓝 (r u / s)) := by
    have c : Continuous (fun h : ℝ => r u / s * exp (-h*s)) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  exact le_of_tendsto lim (eventually_mem_nhdsWithin.mono lower)

#print axioms win_lower
end DelayedInformation.Clocks

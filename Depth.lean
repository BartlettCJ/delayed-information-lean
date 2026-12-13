import Exterior

/-! A uniform finite estimate for the interior and its boundary. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable (P : ∀ i, Source (X i)) (t : ∀ i, X i → X i)

theorem min_width (B : ℕ) (hb : 1 ≤ B) :
    totalH P t - log B ≤ aggregate P t B := by
  apply le_aggregate _ _ hb
  intro d
  obtain ⟨g,e⟩ := best_labels P t d
  rw [e,collect_H]
  exact sub_le_sub_left (capacity P d (fun i => g i ∘ t i)) _

omit [DecidableEq ι] in
theorem aggregate_nonneg (B : ℕ) (hb : 1 ≤ B) : 0 ≤ aggregate P t B :=
  le_aggregate _ _ hb 0 (fun _ => sum_nonneg fun _ _ => loss_nn _ _ _)

def coeff := ∑ i, (variance (P i) (t i) + 1 + 2*log 2)

omit [DecidableEq ι] in
theorem aggregate_cap {r : ℝ} (v : ι → ℝ) (hnn : ∀ i, 0 ≤ v i)
    (hv : ∀ i, v i ≤ H (P i) (t i)) (hr : ∑ i, v i ≤ r) (n : ℕ) (hn : 1 ≤ n) :
    aggregate (blocks P n) (repeatLabel n t) (states (n*r)) ≤
      n * (totalH P t - ∑ i, v i) + coeff P t * √(n:ℝ) := by
  obtain ⟨d,e⟩ := high_split v hnn rfl n
  have fits : states (n * ∑ i, v i) ≤ states (n*r) := by
    apply Nat.pow_le_pow_right (by norm_num)
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)) log2_pos.le)
  let u : Allocation ι (states (n*r)) := ⟨d.size,d.pos,d.fits.trans fits⟩
  apply (aggregate_le _ _ u).trans
  unfold totalH coeff
  rw [← sum_sub_distrib,mul_sum,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have w : 0 ≤ (n:ℝ) * (H (P i) (t i) - v i) := mul_nonneg
    (Nat.cast_nonneg n) (sub_nonneg.mpr (hv i))
  have h : max ((n:ℝ) * H (P i) (t i) - log (d.size i)) 0 ≤
      n * (H (P i) (t i) - v i) + log 2 :=
    max_le (by linarith only [e i]) (add_nonneg w log2_pos.le)
  have b := tail_shift (blocks P n i) (repeatLabel n t i) (log (d.size i)) (n*H (P i) (t i))
  have c : tail (blocks P n i) (repeatLabel n t i) (n*H (P i) (t i)) ≤
      (variance (P i) (t i)+1) * √(n:ℝ) := centred_upper _ _ n hn
  apply (packing_upper _ _ _).trans
  simp only [Msg,u,Fintype.card_fin]
  linarith only [b,c,h,mul_le_mul_of_nonneg_left
    (one_le_sqrt.mpr (show (1:ℝ) ≤ n by exact_mod_cast hn)) log2_pos.le]

variable [∀ i, Nonempty (X i)] [Fintype Y] [DecidableEq Y]
variable (f : (∀ i, X i) → Y)

omit [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)] in
theorem joint_floor (n B : ℕ) (hn : 1 ≤ n) (hb : 1 ≤ B) :
    min (log B) (n * H (independent P) f) -
      ((variance (independent P) f+1)*√(n:ℝ) + log 2) ≤ J P f n B := by
  let Q := iid (independent P) n
  let a := repeatMap f n
  let h := n * H (independent P) f
  letI : Nonempty (Fin B) := ⟨⟨0,hb⟩⟩
  have p := packing_upper Q a (Fin B)
  rw [Fintype.card_fin] at p
  have t := tail_shift Q a (log B) h
  have e : tail Q a h ≤ (variance (independent P) f+1)*√(n:ℝ) :=
    centred_upper _ _ n hn
  have eq : H Q a = h := repeat_entropy _ _ _
  change min (log B) h - _ ≤ H Q a - loss Q a (Fin B)
  rcases le_total (log B) h with u|u
  · rw [min_eq_left u]
    rw [max_eq_left (sub_nonneg.mpr u)] at t
    linarith
  · rw [min_eq_right u]
    rw [max_eq_right (sub_nonpos.mpr u)] at t
    linarith

theorem near_low {r : ℝ} (hr : totalH P (part f) ≤ r) (n : ℕ) (hn : 1 ≤ n) :
    saving P f r n ≤ n * (r-totalH P (part f)) + coeff P (part f) * √(n:ℝ) := by
  have b := states_pos (n*r)
  have h := lower_achieve (blocks P n) (repeatLabel n (part f)) (observe n f) b (parts_common f n)
  rw [repeated_entropy] at h
  have e := aggregate_cap P (part f) (fun i => H (P i) (part f i)) (fun i => H_nn _ _)
    (fun _ => le_rfl) hr n hn
  have l := (rounding (mul_nonneg (Nat.cast_nonneg n) ((total_nn P _).trans hr))).2
  unfold saving V totalH
  unfold totalH at e
  linarith only [l,e,h,(joint_ceiling P f n _ b).1]

theorem near_high {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ totalH P (row f))
    (n : ℕ) (hn : 1 ≤ n) :
    saving P f r n ≤ n * (totalH P (row f)-r) + coeff P (row f) * √(n:ℝ) := by
  let u := totalH P (row f)
  let v := fun i => r/u * H (P i) (row f i)
  have nn : 0 ≤ u := total_nn _ _
  have le : r/u ≤ 1 := by
    rcases nn.eq_or_lt with z|z
    · rw [← z,div_zero]; norm_num
    · exact (div_le_one z).mpr hu
  have hv (i) : v i ≤ H (P i) (row f i) := mul_le_of_le_one_left (H_nn _ _) le
  have e : ∑ i, v i = r := by
    unfold v
    rw [← mul_sum]
    change r/u*u = r
    rcases nn.eq_or_lt with z|z
    · change r ≤ u at hu
      have : r = 0 := le_antisymm (hu.trans z.ge) hr
      simp [this]
    exact div_mul_cancel₀ _ z.ne'
  have t := aggregate_cap P (row f) v
    (fun _ => mul_nonneg (div_nonneg hr nn) (H_nn _ _)) hv e.le n hn
  rw [e] at t
  have b := states_pos (n*r)
  have h := upper_achieve (blocks P n) (repeatLabel n (row f)) (observe n f) b (rows_determine f n)
  rw [output_entropy] at h
  exact ((sub_le_sub (joint_ceiling P f n _ b).2 le_rfl).trans h).trans t

#print axioms near_low
#print axioms near_high
end DelayedInformation.Blocks

import Orders
import Splitting

/-! Exterior rates. All the available bits must be used on the lower side.
A one-bit loss there would swamp the exponential estimate. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

def Decays (g : ℕ → ℝ) : Prop :=
  ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ n, 0 ≤ g n ∧ g n ≤ C*q^n

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] in
theorem sum_decay (g : ℕ → ℝ) (h : ∀ n, 0 ≤ g n)
    (C q : ι → ℝ) (hc : ∀ i, 0 < C i) (hq : ∀ i, 0 < q i) (hu : ∀ i, q i < 1)
    (bound : ∀ n, g n ≤ ∑ i, C i * q i ^ n) : Decays g := by
  obtain ⟨i,_,e⟩ := exists_max_image univ q univ_nonempty
  refine ⟨∑ j, C j,q i,sum_pos (fun j _ => hc j) univ_nonempty,hq i,hu i,
    fun n => ⟨h n,(bound n).trans ?_⟩⟩
  rw [sum_mul]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hq j).le (e j hj) n) (hc j).le

theorem one_bin {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    (Q : Source Ω) (a : Ω → A) : log (1:ℝ) - joint Q a 1 ≤ 0 := by
  have e := loss_le Q a (fun _ => (0 : Fin 1))
  rw [cond_const] at e
  rw [joint,log_one]
  linarith

variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]
variable (P : ∀ i, Source (X i)) (f : (∀ i, X i) → Y)

theorem below_low {r : ℝ} (hr : 0 ≤ r) (h : r < totalH P (part f)) :
    Decays (saving P f r) := by
  let t := part f
  let L := totalH P t
  have hL : 0 < L := hr.trans_lt h
  let v := fun i => r/L * H (P i) (t i)
  have hv (i) : 0 ≤ v i := mul_nonneg (div_nonneg hr hL.le) (H_nn _ _)
  have e : ∑ i, v i = r := by
    unfold v
    rw [← mul_sum]
    exact div_mul_cancel₀ r hL.ne'
  choose d full cap trivial using low_split v hv hr e
  have est (i : ι) :
      ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ n,
        log ((d n).size i) - joint (blocks P n i) (repeatLabel n t i) ((d n).size i) ≤ C*q^n := by
    by_cases a : 0 < H (P i) (t i)
    · have lt : v i < H (P i) (t i) :=
        mul_lt_of_lt_one_left a ((div_lt_one hL).mpr h)
      obtain ⟨C,q,hc,hq,hu,b⟩ := below_entropy _ _ lt (log 2)
      exact ⟨C,q,hc,hq,hu,fun n => b n _ ((d n).pos i) (cap n i)⟩
    · have z := le_antisymm (le_of_not_gt a) (H_nn (P i) (t i))
      refine ⟨1,1/2,one_pos,by norm_num,by norm_num,fun n => ?_⟩
      rw [trivial n i (by simp [v,z]),Nat.cast_one]
      exact (one_bin _ _).trans (by positivity)
  choose C q hc hq hu b using est
  apply sum_decay _ (saving_nn P f r) C q hc hq hu
  intro n
  let B := states (n*r)
  have hb : 1 ≤ B := states_pos _
  have a := lower_achieve (blocks P n) (repeatLabel n t) (observe n f) hb (parts_common f n)
  rw [collect_H] at a
  have e' := sum_le_sum (s := univ) fun i _ => b i n
  simp only [joint,sum_sub_distrib,full] at e'
  apply le_trans _ e'
  have u : aggregate (blocks P n) (repeatLabel n t) B ≤
      ∑ i, loss (blocks P n i) (repeatLabel n t i) (Fin ((d n).size i)) :=
    aggregate_le _ _ (d n)
  unfold saving V
  unfold B at a u
  linarith only [a,u,(joint_ceiling P f n _ (states_pos (n*r))).1]

theorem above_high {r : ℝ} (h : totalH P (row f) < r) :
    Decays (saving P f r) := by
  let t := row f
  let δ := (r - totalH P t) / Fintype.card ι
  have hd : 0 < δ := div_pos (sub_pos.mpr h) (by positivity)
  let v := fun i => H (P i) (t i) + δ
  have hv (i) : 0 ≤ v i := add_nonneg (H_nn _ _) hd.le
  have e : ∑ i, v i = r := by
    simp only [v,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,δ]
    rw [mul_div_cancel₀ _ (by positivity : (Fintype.card ι:ℝ) ≠ 0)]
    unfold totalH
    ring
  choose d cap using high_split v hv e
  have est (i : ι) :
      ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ n,
        loss (blocks P n i) (repeatLabel n t i) (Msg (d n) i) ≤ C*q^n := by
    have lt : H (P i) (t i) < v i := lt_add_of_pos_right _ hd
    obtain ⟨C,q,hc,hq,hu,b⟩ := above_entropy _ _ lt (log 2)
    refine ⟨C,q,hc,hq,hu,fun n => ?_⟩
    have z := b n _ ((d n).pos i) (cap n i)
    rw [joint,sub_sub_cancel] at z
    exact z
  choose C q hc hq hu b using est
  apply sum_decay _ (saving_nn P f r) C q hc hq hu
  intro n
  have hb := states_pos (n*r)
  have a := upper_achieve (blocks P n) (repeatLabel n t) (observe n f) hb (rows_determine f n)
  rw [output_entropy] at a
  apply le_trans _ ((aggregate_le _ _ (d n)).trans (sum_le_sum fun i _ => b i n))
  exact (sub_le_sub (joint_ceiling P f n _ hb).2 le_rfl).trans a

theorem theorem9_exterior {r : ℝ} (hr : 0 ≤ r)
    (h : r < low (independent P) f ∨ high (independent P) f < r) :
    Decays (saving P f r) := by
  rw [low,high,label_entropy,label_entropy] at h
  exact h.elim (below_low P f hr) (above_high P f)

#print axioms theorem9_exterior
end DelayedInformation.Blocks

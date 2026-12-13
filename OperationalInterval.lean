import Converse

/-! Exact coefficient of the finite saving in Theorem 9. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable (P : ∀ i, Source (X i)) (f : (∀ i, X i) → Y)

omit [∀ i, DecidableEq (X i)] in
theorem free_points : allowed P f (fun _ => Eq) = productPoints P f := by
  ext p
  constructor
  · rintro ⟨V,inst,K,hk,_,e⟩
    refine ⟨V,inst,?_⟩
    rw [sep_eq]
    exact ⟨K,hk,e⟩
  · rintro ⟨V,inst,h⟩
    rw [sep_eq] at h
    obtain ⟨K,hk,e⟩ := h
    exact ⟨V,inst,K,hk,fun i _ _ eq => congrArg (K i) eq,e⟩

theorem G_upper {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (hn : 1 ≤ n) :
    V P f n (states (n*r)) ≤ n * G P f r := by
  obtain ⟨d,m,e⟩ := (best_separate (blocks P n) (observe n f) _ (states_pos (n*r))).1
  have h := (capacity (blocks P n) d m).trans (rounding (mul_nonneg (Nat.cast_nonneg n) hr)).2
  have l := entropy_converse P f (fun _ => Eq) m (fun _ _ => rfl)
    (fun i x z u => congrArg (m i) (funext u)) hn h
  rw [e,free_points] at l
  exact l

omit [∀ i, DecidableEq (X i)] in
theorem F_bounds {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (hn : 1 ≤ n) :
    n * F P f r - (variance (independent P) f + 1 + 2*log 2)*√(n:ℝ) ≤
       J P f n (states (n*r)) ∧ J P f n (states (n*r)) ≤ n*F P f r := by
  have b := states_pos (n*r)
  have p := (Nat.cast_nonneg (α:=ℝ) n)
  have w := rounding (mul_nonneg p hr)
  have h := joint_ceiling P f n _ b
  rw [joint_value P f hr,mul_min_of_nonneg _ _ p]
  refine ⟨le_trans ?_ (joint_floor P f n _ hn b),le_min (h.1.trans w.2) h.2⟩
  have t := mul_le_mul_of_nonneg_left (one_le_sqrt.mpr (show (1:ℝ) ≤ n by exact_mod_cast hn)) log2_pos.le
  have e : min (n*r) (n*H (independent P) f) - log 2 ≤
      min (log (states (n*r))) (n * H (independent P) f) :=
    le_min ((sub_le_sub (min_le_left _ _) le_rfl).trans w.1)
      ((sub_le_self _ log2_pos.le).trans (min_le_right _ _))
  linarith only [e,t]

theorem theorem9_coefficient {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |saving P f r n - n * (F P f r - G P f r)| ≤ C * √(n:ℝ) := by
  obtain ⟨A,ha,v⟩ := G_lower P f hr
  let B := variance (independent P) f + 1 + 2*log 2
  have hb : 0 ≤ B := add_nonneg (add_nonneg (second_nn _ _) zero_le_one)
    (mul_nonneg (by norm_num) log2_pos.le)
  refine ⟨A+B,add_nonneg ha hb,fun n hn => ?_⟩
  have a : n*G P f r - A*√(n:ℝ) ≤ V P f n (states (n*r)) := v n hn
  have b := G_upper P f hr n hn
  have j : n * F P f r - B*√(n:ℝ) ≤ J P f n (states (n*r)) ∧
      J P f n (states (n*r)) ≤ n*F P f r := F_bounds P f hr n hn
  unfold saving
  exact abs_le.mpr ⟨by linarith only [b,j.1,mul_nonneg ha (sqrt_nonneg (n:ℝ))],
    by linarith only [a,j.2,mul_nonneg hb (sqrt_nonneg (n:ℝ))]⟩

#print axioms G_upper
#print axioms theorem9_coefficient
end DelayedInformation.Blocks

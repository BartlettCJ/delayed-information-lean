import DelayedInformation

/-!
Realise the optimal joint point by one finite channel, with no external
time-sharing parameter in the optimisation. This matches the ordinary
bottleneck definition in the paper.
-/
noncomputable section
open Finset Real
namespace DelayedInformation

variable {A Y : Type} [Fintype A] [Fintype Y] [DecidableEq Y]
variable (P : Source A) (f : A → Y)

def reveal (t : ℝ) (x : A) : Option Y → ℝ
  | none => 1-t
  | some y => t * code f x y

omit [Fintype A] in
theorem reveal_ok {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : Stoch (reveal f t) := by
  intro x
  constructor
  · rintro (_|y)
    · exact sub_nonneg.mpr ht.2
    · exact mul_nonneg ht.1 ((code_ok f x).1 y)
  · rw [Fintype.sum_option]
    simp only [reveal, ← mul_sum, (code_ok f x).2]
    ring

theorem reveal_rate (t : ℝ) : rate P (reveal f t) = t * H P f := by
  have zero : costCol P (fun _ => 1) = 0 := by
    simp [costCol,linearMass,P.total]
  have c : costCol P (fun _ => 1-t) = 0 := by
    simpa [zero] using homogeneous_cost P (1-t) (fun _ => 1)
  rw [cost_cols, ← code_rate P f, cost_cols]
  unfold columns
  rw [Fintype.sum_option, mul_sum]
  simp only [reveal, c, zero_add, add_zero]
  exact sum_congr rfl fun y _ => homogeneous_cost P t (fun x => code f x y)

theorem joint_attained {R : ℝ} (hr : 0 ≤ R) :
    ∃ K : A → Option Y → ℝ, Stoch K ∧ rate P K ≤ R ∧
      value P f K = min R (H P f) := by
  have choice : ∃ t ∈ Set.Icc (0:ℝ) 1, t * H P f = min R (H P f) := by
    rcases lt_or_ge R (H P f) with h|h
    · have hp := hr.trans_lt h
      exact ⟨R / H P f, ⟨div_nonneg hr hp.le, (div_le_one hp).mpr h.le⟩,
        by rw [min_eq_left h.le, div_mul_cancel₀ _ hp.ne']⟩
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,by rw [one_mul, min_eq_right h]⟩
  obtain ⟨t,ht,he⟩ := choice
  have ok := reveal_ok f ht
  have eq := (reveal_rate P f t).trans he
  have fl : Flat f (reveal f t) := by
    intro x z hx
    funext u
    cases u <;> simp [reveal,code,hx]
  exact ⟨_,ok,eq.le.trans (min_le_left _ _), ((dataProcessing P f _ ok).2.mpr fl).trans eq⟩

theorem ordinary_joint {R : ℝ} (hr : 0 ≤ R) :
    IsGreatest {v | ∃ r ≤ R, (r,v) ∈ jointSet P f} (best (jointSet P f) R) := by
  rw [joint_formula P f hr]
  constructor
  · obtain ⟨K,hk,le,e⟩ := joint_attained P f hr
    exact ⟨_,le,Option Y,inferInstance,K,hk,Prod.ext rfl e⟩
  · rintro v ⟨r,le,D,inst,K,hk,e⟩
    have a : rate P K = r := congrArg Prod.fst e
    have b : value P f K = v := congrArg Prod.snd e
    rw [← b]
    exact le_min ((dataProcessing P f K hk).1.trans (a.le.trans le)) (saturation P f K hk).1

#print axioms ordinary_joint
end DelayedInformation

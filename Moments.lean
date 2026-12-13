import Frontier
import Sparsify

/-!
The two information coordinates as sums of positively homogeneous functions
of channel columns. Rescaling one local column rescales a whole slice of the
product channel, so the two additional moments suffice for each alphabet.
-/
noncomputable section
open Finset Real
namespace DelayedInformation

variable {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y] [DecidableEq Y]

def linearMass (P : Source A) (k : A → ℝ) := ∑ x, P.p x * k x

def blockMass (P : Source A) (f : A → Y) (k : A → ℝ) (y : Y) :=
  ∑ x ∈ cell f y, P.p x * k x

def costCol (P : Source A) (k : A → ℝ) :=
  negMulLog (linearMass P k) - ∑ x, P.p x * negMulLog (k x)

def resCol (P : Source A) (f : A → Y) (k : A → ℝ) :=
  (∑ y, negMulLog (blockMass P f k y)) - negMulLog (linearMass P k)

def columns (C : (A → ℝ) → ℝ) (K : A → B → ℝ) := ∑ u, C (fun x => K x u)

theorem cost_cols (P : Source A) (K : A → B → ℝ) :
    rate P K = columns (costCol P) K := by
  unfold columns costCol linearMass rate out
  rw [sum_sub_distrib]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]

theorem res_cols (P : Source A) (f : A → Y) (K : A → B → ℝ) :
    residual P f K = columns (resCol P f) K := by
  unfold columns resCol linearMass blockMass residual joint out
  rw [sum_sub_distrib, sum_comm]

def degreeOne (C : (A → ℝ) → ℝ) := ∀ (t : ℝ) (k : A → ℝ),
  C (fun x => t * k x) = t * C k

theorem homogeneous_mass (P : Source A) (s : Finset A) (t : ℝ) (k : A → ℝ) :
    (∑ x ∈ s, P.p x * (t * k x)) = t * (∑ x ∈ s, P.p x * k x) := by
  rw [mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem homogeneous_cost (P : Source A) : degreeOne (costCol P) := by
  intro t k
  have e : (∑ x, P.p x * (k x * negMulLog t + t * negMulLog (k x))) =
      (∑ x, P.p x * k x) * negMulLog t + t * ∑ x, P.p x * negMulLog (k x) := by
    rw [sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  unfold costCol linearMass
  rw [homogeneous_mass, negMulLog_mul]
  simp_rw [negMulLog_mul t, e]
  ring

theorem homogeneous_res (P : Source A) (f : A → Y) : degreeOne (resCol P f) := by
  intro t k
  unfold resCol linearMass blockMass
  simp_rw [homogeneous_mass P _ t, negMulLog_mul t]
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_cells]
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X V : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (V i)]

def slice [∀ i, DecidableEq (V i)] (K : Family X V) (i : ι) (C : ((∀ j, X j) → ℝ) → ℝ) (v : V i) :=
  ∑ u : ∀ j, V j, if u i = v then C (fun x => together K x u) else 0

def scaleAt (K : Family X V) (i : ι) (w : V i → ℝ) : Family X V :=
  fun j a v => Function.update (fun j (_ : V j) => (1:ℝ)) i w j v * K j a v

omit [∀ i, Fintype (X i)] in
theorem scale_col [∀ i, DecidableEq (V i)] (K : Family X V) (i : ι) (w : V i → ℝ)
    (C : ((∀ j, X j) → ℝ) → ℝ) (hc : degreeOne C)
    (hm : ∑ v, w v * slice K i C v = ∑ v, slice K i C v) :
    columns C (together (scaleAt K i w)) = columns C (together K) := by
  have e (u : ∀ j, V j) (x : ∀ j, X j) :
      together (scaleAt K i w) x u = w (u i) * together K x u := by
    unfold together scaleAt
    rw [prod_mul_distrib]
    congr 1
    rw [prod_eq_single i]
    · simp
    · intro j _ h
      simp [Function.update_of_ne h]
    · exact fun h => (h (mem_univ i)).elim
  unfold columns
  simp_rw [e, fun u => hc (w (u i)) (fun x => together K x u)]
  unfold slice at hm
  simp only [mul_sum, mul_ite, mul_zero] at hm
  rw [sum_comm, sum_comm (t := univ (α := ∀ j, V j))] at hm
  simpa using hm

def small {A B : Type} (k : A → B → ℝ) (n : ℕ) :=
  ∃ s : Finset B, s.card ≤ n ∧ ∀ v, v ∉ s → ∀ a, k a v = 0

variable (P : Source (∀ i, X i)) (f : (∀ i, X i) → Y)

theorem trim (K : Family X V) (hk : legal K) (i : ι) :
    ∃ L : Family X V, legal L ∧ pt P f (together L) = pt P f (together K) ∧
      small (L i) (Fintype.card (X i) + 2) ∧ ∀ j, j ≠ i → L j = K j := by
  classical
  let a : V i → X i ⊕ Bool → ℝ := fun v d => match d with
    | .inl x => K i x v
    | .inr true => slice K i (costCol P) v
    | .inr false => slice K i (resCol P f) v
  obtain ⟨w,hw,sz,hm⟩ := thin a
  let L := scaleAt K i w
  have li (x : X i) (v : V i) : L i x v = w v * K i x v := by simp [L,scaleAt]
  have lj (j : ι) (ne : j ≠ i) : L j = K j := by
    funext x v
    simp [L,scaleAt,Function.update_of_ne ne]
  refine ⟨L,?_,?_,?_,lj⟩
  · intro j
    by_cases he : j = i
    · subst j
      intro x
      constructor
      · exact fun v => by rw [li]; exact mul_nonneg (hw v) ((hk i x).1 v)
      · simp_rw [li]
        exact (hm (.inl x)).trans (hk i x).2
    · rw [lj j he]
      exact hk j
  · unfold pt value
    rw [cost_cols, cost_cols, res_cols, res_cols]
    exact Prod.ext (scale_col K i w _ (homogeneous_cost P) (hm (.inr true)))
      (congrArg (fun r => H P f - r)
        (scale_col K i w _ (homogeneous_res P f) (hm (.inr false))))
  · refine ⟨active w, by simpa using sz, fun v ne x => ?_⟩
    have wz := (hw v).eq_or_lt.resolve_right (fun hp => ne (mem_filter.mpr ⟨mem_univ _,hp⟩))
    rw [li, ← wz, zero_mul]

theorem trim_all (K : Family X V) (hk : legal K) (s : Finset ι) :
    ∃ L : Family X V, legal L ∧ pt P f (together L) = pt P f (together K) ∧
      ∀ i ∈ s, small (L i) (Fintype.card (X i) + 2) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨K,hk,rfl,by simp⟩
  | @insert i s ne ih =>
    obtain ⟨M,hm,e,sm⟩ := ih
    obtain ⟨L,hl,u,si,rest⟩ := trim P f M hm i
    refine ⟨L,hl,u.trans e,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|h
    · exact si
    · rw [rest _ (fun hji => ne (hji ▸ h))]
      exact sm j h

end DelayedInformation

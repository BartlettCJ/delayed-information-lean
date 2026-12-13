import Independent
import Recode

/-!
Theorem 9, single-letter part. Both optimisations range over
arbitrary finite alphabets and all finite time shares. No hypothesis
of attainment, auxiliary cardinality bound, or channel regularity is needed.
-/
noncomputable section
open Finset
namespace DelayedInformation

variable {ι Y : Type} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type} [∀ i, Fintype (X i)] [Fintype Y] [DecidableEq Y]
variable (P : ∀ i, Source (X i)) (f : (∀ i, X i) → Y)

/-- All product points of Section 6.1 before time sharing. -/
def productPoints : Set Point :=
  {p | ∃ (V : ι → Type) (_inst : ∀ i, Fintype (V i)), p ∈ separate P f V}

abbrev Cap (X : ι → Type) (i : ι) := X i ⊕ Bool

/-- Preserve both coordinates exactly while reducing every auxiliary
alphabet to at most the size of the input alphabet plus two. -/
theorem cardinality : productPoints P f = separate P f (Cap X) := by
  classical
  ext p
  constructor
  · rintro ⟨V,inst,hp⟩
    rw [sep_eq] at hp ⊢
    obtain ⟨K,hk,rfl⟩ := hp
    obtain ⟨L,hl,e,smallL⟩ := trim_all (independent P) f K hk univ
    have red (i : ι) : ∃ m : X i → Cap X i → ℝ, Nonempty (Recode (L i) m) := by
      apply recode_exists
      simpa [Cap] using smallL i (mem_univ i)
    choose M hm using red
    let r := fun i => Classical.choice (hm i)
    exact ⟨M,fun i => (r i).stoch (hl i),
      (recode_pt (independent P) f (recodeProduct r)).symm.trans e⟩
  · exact fun hp => ⟨Cap X,inferInstance,hp⟩

def G (R : ℝ) := best (productPoints P f) R
def F (R : ℝ) := best (jointSet (independent P) f) R

theorem joint_value {R : ℝ} (hr : 0 ≤ R) : F P f R = min R (H (independent P) f) :=
  joint_formula _ _ hr

theorem separate_le_joint {R : ℝ} (hr : 0 ≤ R) : G P f R ≤ F P f R := by
  classical
  rw [joint_value P f hr, G, cardinality, sep_eq]
  apply best_le _ _ hr
  · let x : ∀ i, Cap X i := fun _ => .inr true
    have m : pt (independent P) f (code (fun _ => x)) ∈ sepSet (independent P) f (Cap X) := by
      refine ⟨fun i => code (fun _ => x i),fun i => code_ok _,?_⟩
      apply congrArg (pt (independent P) f)
      funext a u
      simp only [together, code, Fintype.prod_boole, funext_iff]
    rw [code_zero] at m
    exact m
  · rintro _ ⟨K,hk,rfl⟩
    exact ⟨(dataProcessing _ _ _ (joint_kernel K hk)).1,
      (saturation _ _ _ (joint_kernel K hk)).1⟩

variable [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]

/-- The strict interval, with the exact entropy sums in the manuscript. -/
theorem theorem9 {R : ℝ} (hr : 0 ≤ R) :
    G P f R < F P f R ↔
      (∑ i, H (P i) (part f i)) < R ∧ R < (∑ i, H (P i) (row f i)) := by
  rw [G, cardinality, F]
  exact interval P f (V := Cap X) (fun _ => ⟨Sum.inl, Sum.inl_injective⟩) hr

/-- The two endpoints themselves are included in the equality set. -/
theorem outside {R : ℝ} (hr : 0 ≤ R) :
    G P f R = F P f R ↔
      R ≤ ∑ i, H (P i) (part f i) ∨ (∑ i, H (P i) (row f i)) ≤ R := by
  rw [← (separate_le_joint P f hr).not_lt_iff_eq, theorem9 P f hr]
  exact not_and_or.trans (or_congr not_lt not_lt)

#print axioms cardinality
#print axioms joint_value
#print axioms theorem9
#print axioms outside
end DelayedInformation

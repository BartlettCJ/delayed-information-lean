import DelayedInformation

/-! The interval collapses exactly for observations equivalent to local labels. -/
noncomputable section
namespace DelayedInformation
open Finset

variable {A B Y : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y]

/-- A coarser deterministic partition has smaller entropy. With full support
equality is equivalent to the partitions being the same up to labelling. -/
theorem coarsen (P : Source A) (f : A → Y) (g : A → B)
    (coarse : ∀ x z, g x = g z → f x = f z) :
    H P f ≤ H P g ∧ (H P f = H P g ↔ ∀ x z, f x = f z → g x = g z) := by
  have read : Reads f (code g) := fun x z u hx hz =>
    coarse x z (((code_pos g x u).mp hx).trans ((code_pos g z u).mp hz).symm)
  have d := dataProcessing P f (code g) (code_ok g)
  rw [(saturation P f _ (code_ok g)).2.mpr read, code_rate] at d
  refine ⟨d.1,d.2.trans ⟨?_,?_⟩⟩
  · intro flat x z he
    apply (code_pos g x (g z)).mp
    rw [flat x z he]
    exact (code_pos _ _ _).mpr rfl
  · intro refines x z he
    funext u
    simp only [code, refines x z he]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
variable (P : Source (∀ i, X i)) (f : (∀ i, X i) → Y)

def localObservation (f : (∀ i, X i) → Y) : Prop :=
  ∃ g : ∀ i, X i → X i, ∀ x z, f x = f z ↔ labels g x = labels g z

theorem thresholds : low P f ≤ H P f ∧ H P f ≤ high P f :=
  ⟨(coarsen P _ _ (part_factors f)).1, (coarsen P _ _ (row_factors f)).1⟩

theorem collapse : low P f = high P f ↔ localObservation f := by
  obtain ⟨a,b⟩ := thresholds P f
  constructor
  · intro eq
    have e : H P (labels (part f)) = H P f := le_antisymm a (b.trans eq.ge)
    have back := (coarsen P _ _ (part_factors f)).2.mp e
    exact ⟨part f,fun x z => ⟨part_factors f x z, back x z⟩⟩
  · rintro ⟨g,eq⟩
    let K : Family X X := fun i => code (g i)
    have hk : legal K := fun i => code_ok _
    have ce : together K = code (labels g) := by
      funext x u
      simp only [together, K, labels, code, Fintype.prod_boole, funext_iff]
    have fl : Flat f (together K) := by
      rw [ce]
      intro x z h
      funext u
      simp only [code, (eq x z).mp h]
    have rd : Reads f (together K) := by
      rw [ce]
      intro x z u hx hz
      exact (eq x z).mpr (((code_pos _ _ _).mp hx).trans ((code_pos _ _ _).mp hz).symm)
    have st := joint_kernel K hk
    have l : rate P (together K) ≤ low P f :=
      ((dataProcessing P _ _ st).2.mpr (common_flat K hk f fl)).symm.le.trans
        (saturation P _ _ st).1
    have u : high P f ≤ rate P (together K) :=
      ((saturation P _ _ st).2.mpr (rows_read K hk f rd)).symm.le.trans
        (dataProcessing P _ _ st).1
    exact le_antisymm (a.trans b) (u.trans l)

theorem interior (h : low P f < high P f) :
    low P f < H P f ∧ H P f < high P f := by
  have ne : ¬localObservation f := fun g => h.ne ((collapse P f).mpr g)
  obtain ⟨a,b⟩ := thresholds P f
  refine ⟨a.lt_of_ne (fun e => ne ?_), b.lt_of_ne (fun e => ne ?_)⟩
  · have back := (coarsen P _ _ (part_factors f)).2.mp e
    exact ⟨part f,fun x z => ⟨part_factors f x z, back x z⟩⟩
  · have back := (coarsen P _ _ (row_factors f)).2.mp e
    exact ⟨row f,fun x z => ⟨back x z, row_factors f x z⟩⟩

#print axioms thresholds
#print axioms collapse
#print axioms interior
end DelayedInformation

import ClockLaw

/-! Preserve every required comparison event using a finite design.
Only positive-mass cells of the finite Boolean partition are kept. -/
noncomputable section
open MeasureTheory Finset Real
open scoped Classical
namespace DelayedInformation.Clocks

variable {U I : Type} [Fintype U] [Fintype I]

def flag (E : I → Set (U → ℝ)) (x : U → ℝ) (i : I) : Bool := decide (x ∈ E i)

theorem finite_events (E : I → Set (U → ℝ)) (me : ∀ i, MeasurableSet (E i)) :
    ∃ (D : Type) (_ : Fintype D) (P : Source D) (x : D → U → ℝ),
      (∀ d, x d ∈ cube U) ∧ ∀ i,
        (∑ d, if x d ∈ E i then P.p d else 0) = volume.real (cube U ∩ E i) := by
  let A := fun b : I → Bool => cube U ∩ {x | flag E x = b}
  let w := fun b => volume.real (A b)
  have ma (b : I → Bool) : MeasurableSet (A b) := by
    refine MeasurableSet.inter (MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ioo)) ?_
    simp only [funext_iff,Set.setOf_forall]
    apply MeasurableSet.iInter
    intro i
    cases e : b i
    · simpa only [flag,decide_eq_false_iff_not,Set.compl_setOf] using (me i).compl
    · simpa only [flag,decide_eq_true_eq,Set.setOf_mem_eq] using me i
  have part (s : Finset (I → Bool)) :
      (∑ b ∈ s, w b) = volume.real (cube U ∩ {x | flag E x ∈ s}) := by
    have dis : Set.PairwiseDisjoint (s : Set (I → Bool)) A := by
      intro i _ j _ h
      exact Set.disjoint_left.mpr fun _ p q => h (p.2.symm.trans q.2)
    have z : (⋃ i ∈ s, A i) = cube U ∩ {x | flag E x ∈ s} := by
      ext x
      simp only [A,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
      exact ⟨fun ⟨_,hi,hx,he⟩ => ⟨hx,he.symm ▸ hi⟩,fun ⟨p,q⟩ => ⟨_,q,p,rfl⟩⟩
    rw [← z,measureReal_biUnion_finset dis (fun b _ => ma b)
      (fun _ _ => cube_fin Set.inter_subset_left)]
  let good := univ.filter fun b => 0 < w b
  have nn (b) : 0 ≤ w b := ENNReal.toReal_nonneg
  have trim (f : (I → Bool) → ℝ) (zero : ∀ b, w b = 0 → f b = 0) :
      (∑ b : ↥good, f b) = ∑ b, f b := by
    change (∑ b ∈ good.attach, f b.val) = _
    rw [Finset.sum_attach good f]
    exact sum_subset (subset_univ _) fun b hb h =>
      zero b (le_antisymm (le_of_not_gt fun c => h (mem_filter.mpr ⟨hb,c⟩)) (nn b))
  have mass : ∑ b : ↥good, w b = 1 := by
    rw [trim w (fun _ h => h),part]
    simp [measureReal_def,cube_vol]
  let P : Source (↥good) := ⟨fun b => w b,fun b => (mem_filter.mp b.2).2,mass⟩
  have pick (b : ↥good) : (A b).Nonempty := by
    by_contra h
    have v : 0 < w b := P.pos b
    simp [w,Set.not_nonempty_iff_eq_empty.mp h] at v
  choose x hx using pick
  refine ⟨↥good,inferInstance,P,x,fun b => (hx b).1,?_⟩
  intro i
  let f := fun b : I → Bool => if b i then w b else 0
  have eq (b : ↥good) : (if x b ∈ E i then P.p b else 0) = f b := by
    have e : flag E (x b) = b.val := (hx b).2
    unfold f
    rw [← e]
    simp [flag,P]
    rw [e]
  simp_rw [eq]
  rw [trim f (fun b hb => by simp [f,hb])]
  unfold f
  rw [← sum_filter,part]
  simp [flag]

def beats (r : U → ℝ) (u : U) (t : U → ℝ) : Prop :=
  ∀ v, v ≠ u → r v * t u < r u * t v

theorem sample [DecidableEq U] (r : I → U → ℝ) (target : I → U)
    (hr : ∀ i v, 0 ≤ r i v) :
    ∃ (D : Type) (_ : Fintype D) (P : Source D) (t : D → U → ℝ),
      (∀ d u, 0 < t d u) ∧ ∀ i, 0 < r i (target i) →
        r i (target i) / ∑ j, r i j ≤
        ∑ d, if beats (r i) (target i) (t d) then P.p d else 0 := by
  obtain ⟨D,inst,P,x,hx,law⟩ := finite_events (fun i => win (r i) (target i))
    (fun _ => win_meas _ _)
  refine ⟨D,inst,P,fun d u => -log (x d u),fun d u => ?_,fun i hi => ?_⟩
  · have a := Set.mem_univ_pi.mp (hx d) u
    exact neg_pos.mpr (log_neg a.1 a.2)
  · apply (win_lower _ _ (hr i) hi).trans
    rw [← law i]
    apply le_of_eq
    apply sum_congr rfl
    intro d _
    apply if_congr _ rfl rfl
    rfl

#print axioms finite_events
#print axioms sample
end DelayedInformation.Clocks

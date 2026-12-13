import PrivateNoise
import Mathlib.Analysis.Convex.Combination

/-! A compact parametrisation of the planar hull by three labelled slots. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks


theorem triangle {A : Set Point} (z : (0,0) ∈ A) {p : Point} (hp : p ∈ convexHull ℝ A) :
    ∃ (t : Fin 3 → ℝ) (q : Fin 3 → Point), (∀ j, 0 ≤ t j) ∧ ∑ j, t j = 1 ∧
      (∀ j, q j ∈ A) ∧ ∑ j, t j • q j = p := by
  classical
  obtain ⟨I,_,a,f,pos,tot,m,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hp
  let d : I → Option Bool → ℝ := fun i k => match k with
    | none => a i
    | some true => (a i • f i).1
    | some false => (a i • f i).2
  obtain ⟨w,hw,sz,e⟩ := thin d
  let k := fun (_ : Unit) i => w i * a i
  have sm : small k (Fintype.card (Fin 3)) := by
    refine ⟨active w,by simpa using sz,fun i ni _ => ?_⟩
    have u := (hw i).eq_or_lt.resolve_right fun l => ni (mem_filter.mpr ⟨mem_univ _,l⟩)
    simp [k,← u]
  obtain ⟨l,⟨r⟩⟩ := recode_exists sm
  have ok : Stoch k := fun _ => ⟨fun i => mul_nonneg (hw _) (pos _),(e none).trans tot⟩
  let g (j : Fin 3) := if h : ∃ i ∈ r.s, r.e i = j then f h.choose else (0,0)
  refine ⟨l (),g,(r.stoch ok ()).1,(r.stoch ok ()).2,?_,?_⟩
  · intro j
    unfold g
    split
    · exact m _
    exact z
  have h : ∑ j, l () j • g j = ∑ i, k () i • f i := by
    rw [← sum_subset (subset_univ r.s) (fun i _ hi => by rw [r.old i hi (),zero_smul]),
      ← sum_subset (subset_univ (r.s.image r.e)) (fun j _ hj => by
        rw [r.new j (fun i hi he => hj (mem_image.mpr ⟨i,hi,he⟩)) (),zero_smul])]
    rw [sum_image (show Set.InjOn r.e ↑r.s from fun v hv u hu => r.inj v hv u hu)]
    apply sum_congr rfl
    intro i hi
    have a : ∃ j ∈ r.s, r.e j = r.e i := ⟨i,hi,rfl⟩
    simp only [g,dif_pos a,r.keep i hi,r.inj _ a.choose_spec.1 i hi a.choose_spec.2]
  rw [h]
  apply Prod.ext
  · simpa [Prod.fst_sum,d,k,mul_assoc] using e (some true)
  simpa [Prod.snd_sum,d,k,mul_assoc] using e (some false)

theorem compact_plane {A : Set Point} (z : (0,0) ∈ A) (ca : IsCompact A) :
    IsCompact (convexHull ℝ A) := by
  let R : Set (Fin 3 → ℝ) := Set.Icc 0 1 ∩ {t | ∑ i, t i = 1}
  have kr : IsCompact R := isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  let f := fun u : (Fin 3 → ℝ) × (Fin 3 → Point) => ∑ i, u.1 i • u.2 i
  have eq : convexHull ℝ A = f '' (R ×ˢ Set.univ.pi (fun _ : Fin 3 => A)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨t,q,h,e,m,rfl⟩ := triangle z hp
      exact ⟨(t,q),⟨⟨⟨h,fun i => (single_le_sum (f := t) (fun j _ => h j)
        (mem_univ i)).trans_eq e⟩,e⟩,fun i _ => m i⟩,rfl⟩
    rintro ⟨⟨t,q⟩,⟨⟨⟨h,_⟩,e⟩,m⟩,rfl⟩
    exact mem_convexHull_of_exists_fintype t q h e (fun i => m i (Set.mem_univ _)) rfl
  rw [eq]
  exact (kr.prod (isCompact_univ_pi fun _ => ca)).image (by unfold f; fun_prop)

#print axioms compact_plane
end DelayedInformation.Blocks

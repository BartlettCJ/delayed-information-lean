import Fractional

/-! A threshold with any desired selected mass, including an arbitrary tie. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω : Type} [Fintype Ω] (P : Source Ω)

theorem select_tail (v : Ω → ℝ) {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) :
    ∃ (t : ℝ) (w : Ω → ℝ), (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≤ 1) ∧
      (∀ x, t < v x → w x = 1) ∧ (∀ x, v x < t → w x = 0) ∧
      ∑ x, w x * P.p x = q := by
  classical
  letI : Nonempty Ω := by
    by_contra h
    letI : IsEmpty Ω := not_nonempty_iff.mp h
    have := P.total
    simp at this
  let tail := fun t => univ.filter (fun x => t ≤ v x)
  let s := univ.filter fun x => q ≤ ∑ z ∈ tail (v x), P.p z
  have ne : s.Nonempty := by
    obtain ⟨x,hx,h⟩ := exists_min_image univ v univ_nonempty
    have a : tail (v x) = univ := by ext z; simp [tail,h z (mem_univ _)]
    exact ⟨x,mem_filter.mpr ⟨hx,by rw [a,P.total]; exact hu⟩⟩
  obtain ⟨x,hx,h⟩ := exists_max_image s v ne
  let t := v x
  let above := univ.filter fun z => t < v z
  let a := ∑ z ∈ above, P.p z
  let b := ∑ z ∈ tail t, P.p z
  have hb : q ≤ b := (mem_filter.mp hx).2
  have ha : a < q := by
    by_cases z : above.Nonempty
    · obtain ⟨y,hy,e⟩ := exists_min_image above v z
      have u : t < v y := (mem_filter.mp hy).2
      have sub : above ⊆ tail (v y) := fun w hw => mem_filter.mpr ⟨mem_univ _,e w hw⟩
      by_contra! r
      exact (not_le.mpr u) (h y (mem_filter.mpr ⟨mem_univ _,r.trans
        (sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => (P.pos w).le))⟩))
    · simpa [a,not_nonempty_iff_eq_empty.mp z] using hq
  let p := (q-a)/(b-a)
  have pos := sub_pos.mpr (ha.trans_le hb)
  have pp : 0 ≤ p := div_nonneg (sub_nonneg.mpr ha.le) pos.le
  have pl : p ≤ 1 := (div_le_one pos).mpr (by linarith)
  let w := fun z => (1-p) * (if t < v z then 1 else 0) + p * (if t ≤ v z then 1 else 0)
  refine ⟨t,w,?_,?_,?_,?_,?_⟩
  · intro z
    unfold w
    split_ifs <;> linarith
  · intro z
    unfold w
    split_ifs <;> linarith
  · intro z e
    simp [w,e,e.le]
  · intro z e
    simp [w,not_lt.mpr e.le,not_le.mpr e]
  · have eq : p * (b-a) = q-a := div_mul_cancel₀ _ pos.ne'
    have u : (∑ z, w z * P.p z) = (1-p) * a + p * b := by
      simp only [a,b,above,tail,sum_filter,w,add_mul,mul_assoc,ite_mul,one_mul,zero_mul,
        sum_add_distrib,← mul_sum]
    rw [u]
    linarith only [eq]

#print axioms select_tail
end DelayedInformation.Blocks

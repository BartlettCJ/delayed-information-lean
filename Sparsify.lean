import Info
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Exact finite moment reduction by eliminating dependent positive columns. -/
noncomputable section
open Finset
namespace DelayedInformation

variable {V D : Type} [Fintype V] [Fintype D]

def active (w : V → ℝ) := univ.filter fun v => 0 < w v

theorem thin (a : V → D → ℝ) :
    ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧ (active w).card ≤ Fintype.card D ∧
      ∀ d, ∑ v, w v * a v d = ∑ v, a v d := by
  classical
  let valid := fun (n : ℕ) => ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧
    (active w).card = n ∧ ∀ d, ∑ v, w v * a v d = ∑ v, a v d
  have init : ∃ n, valid n := ⟨_,fun _ => 1, fun _ => zero_le_one, rfl, fun _ => by simp⟩
  obtain ⟨w,hw,sz,eq⟩ := Nat.find_spec init
  refine ⟨w,hw,?_,eq⟩
  let s := active w
  by_contra! big
  have dep : ¬ LinearIndependent ℝ (fun v : s => a v.val) := by
    intro li
    have h := li.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi] at h
    exact (not_le_of_gt big) h
  rw [Fintype.linearIndependent_iff] at dep
  push_neg at dep
  obtain ⟨g,hg,j,hj⟩ := dep
  have dir : ∃ b : s → ℝ, (∑ v : s, b v • a v.val) = 0 ∧ 0 < b j := by
    rcases lt_or_gt_of_ne hj with neg|pos
    · exact ⟨fun v => -g v, by simp only [neg_smul, sum_neg_distrib, hg, neg_zero], neg_pos.mpr neg⟩
    · exact ⟨g,hg,pos⟩
  obtain ⟨b,hb,pj⟩ := dir
  let c (v : V) := if h : v ∈ s then b ⟨v,h⟩ else 0
  have cs (v : s) : c v.val = b v := by simp only [c,dif_pos v.property]
  have cp (v) (h : 0 < c v) : v ∈ s := by
    by_contra ne
    simp [c,ne] at h
  have maxsupp : (active c).Nonempty :=
    ⟨j.val,mem_filter.mpr ⟨mem_univ _,by rw [cs]; exact pj⟩⟩
  obtain ⟨k,hk,hmin⟩ := exists_min_image (active c) (fun v => w v/c v) maxsupp
  have pk := (mem_filter.mp hk).2
  let t := w k / c k
  have ht : 0 ≤ t := div_nonneg (hw k) pk.le
  let w' (v : V) := w v - t * c v
  have nn (v) : 0 ≤ w' v := by
    apply sub_nonneg.mpr
    rcases le_or_gt (c v) 0 with hn|hp
    · exact (mul_nonpos_of_nonneg_of_nonpos ht hn).trans (hw v)
    · exact (le_div_iff₀ hp).mp (hmin v (mem_filter.mpr ⟨mem_univ _,hp⟩))
  have sub : active w' ⊆ s := by
    intro v hv
    by_contra he
    have hv' := (mem_filter.mp hv).2
    have hn : ¬ 0 < w v := fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [w', c, he, hn] at hv'
  have strict : active w' ⊂ s := by
    refine (ssubset_iff_of_subset sub).mpr ⟨k,cp k pk,?_⟩
    simp [active,w',t,div_mul_cancel₀ _ pk.ne']
  have closed (d : D) : ∑ v, c v * a v d = 0 := by
    rw [← sum_subset (subset_univ s) (f := fun v => c v * a v d)
      (fun v _ ne => by simp [c,ne]), sum_subtype s (p := fun v => v ∈ s) (fun _ => Iff.rfl)]
    have u := congrFun hb d
    simp only [sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at u
    simp_rw [cs]
    exact u
  have smaller : valid (active w').card := by
    refine ⟨w',nn,rfl,fun d => ?_⟩
    simp only [w', sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, closed, mul_zero,
      sub_zero, eq]
  have h := Nat.find_min' init smaller
  rw [← sz] at h
  exact (not_le_of_gt (card_lt_card strict)) h

#print axioms thin
end DelayedInformation

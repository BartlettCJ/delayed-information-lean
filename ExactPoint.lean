import PoolMinimum
import LocalMinimum

/-! Attainment at the prescribed rate, including the endpoints. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks


theorem exact_point {A : Set Point} {s v : ℝ} (comp : IsCompact A)
    (cv : Convex ℝ A) (zero : (0,0) ∈ A) (full : (s,v) ∈ A)
    (cap : ∀ p ∈ A, sides v p) : ExactGraph A s (best A) := by
  have lo (p : Point) (hp : p ∈ A) : p.2 ≤ best A p.1 :=
    lower_best cap le_rfl (subset_convexHull ℝ A hp)
  refine ⟨?_,lo⟩
  intro r hr rs
  refine ⟨?_,(best_le zero cap hr).trans (min_le_left _ _)⟩
  have c := comp.inter_right (isClosed_le (continuous_fst : Continuous (Prod.fst : Point → ℝ))
    (continuous_const (y := r)))
  obtain ⟨p,⟨hp,l⟩,maximal⟩ := c.exists_isMaxOn ⟨(0,0),zero,hr⟩ continuous_snd.continuousOn
  change p.1 ≤ r at l
  have u : best A r ≤ p.2 := by
    apply csSup_le
    · exact ⟨0,0,hr,subset_convexHull ℝ _ zero⟩
    rintro w ⟨t,ht,hw⟩
    rw [cv.convexHull_eq] at hw
    exact maximal (show (t,w) ∈ A ∩ {x | x.1 ≤ r} from ⟨hw,ht⟩)
  suffices ∃ w, (r,w) ∈ A ∧ p.2 ≤ w by
    obtain ⟨w,hw,le⟩ := this
    rwa [le_antisymm (u.trans le) (lo (r,w) hw)]
  rcases l.eq_or_lt with l|l
  · exact ⟨p.2,by rwa [← l,Prod.mk.eta],le_rfl⟩
  have h := sub_pos.mpr (l.trans_le rs)
  let a := (r-p.1)/(s-p.1)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr l.le) h.le
  have b : a ≤ 1 := (div_le_one h).mpr (sub_le_sub rs le_rfl)
  have e : a*(s-p.1) = r-p.1 := div_mul_cancel₀ _ h.ne'
  have m := cv full hp ha (sub_nonneg.mpr b) (show a+(1-a)=1 by ring)
  change (a*s+(1-a)*p.1,a*v+(1-a)*p.2) ∈ A at m
  rw [show a*s+(1-a)*p.1 = r by linarith only [e]] at m
  exact ⟨_,m,by linarith only [mul_nonneg ha (sub_nonneg.mpr (cap p hp).2)]⟩

#print axioms exact_point
end DelayedInformation.Blocks

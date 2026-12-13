import Info

/-!
A quantitative separation argument. Each of the two supporting lines
has a compact contact set. Affine upper bounds separate a fixed interior
budget even from the supremum over all finite time shares.
-/
noncomputable section
namespace DelayedInformation
open Set

abbrev Point := ℝ × ℝ

def vals (A : Set Point) (R : ℝ) : Set ℝ :=
  {v | ∃ r ≤ R, (r,v) ∈ convexHull ℝ A}

def best (A : Set Point) (R : ℝ) := sSup (vals A R)

def sides (h : ℝ) (p : Point) := p.2 ≤ p.1 ∧ p.2 ≤ h

theorem carry {A : Set Point} {b : Point → ℝ}
    (hb : ∀ p ∈ A, b p ≤ 0)
    (add : ∀ (p q : Point) (x y : ℝ), x + y = 1 →
      b (x • p + y • q) = x * b p + y * b q) :
    ∀ p ∈ convexHull ℝ A, b p ≤ 0 := by
  have cv : Convex ℝ {p | b p ≤ 0} := by
    intro p hp q hq x y hx hy e
    change b _ ≤ 0
    rw [add _ _ _ _ e]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hx hp) (mul_nonpos_of_nonneg_of_nonpos hy hq)
  exact fun _ h => convexHull_min (fun p hp => hb p hp) cv h

theorem carrySides {A : Set Point} {h : ℝ} (s : ∀ p ∈ A, sides h p) :
    ∀ p ∈ convexHull ℝ A, sides h p := by
  have cv : Convex ℝ {p | sides h p} := by
    intro p hp q hq x y hx hy e
    change x*p.2 + y*q.2 ≤ x*p.1 + y*q.1 ∧ x*p.2 + y*q.2 ≤ h
    obtain ⟨a,b⟩ := (show sides h p from hp)
    obtain ⟨c,d⟩ := (show sides h q from hq)
    refine ⟨add_le_add (mul_le_mul_of_nonneg_left a hx) (mul_le_mul_of_nonneg_left c hy), ?_⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left b hx) (mul_le_mul_of_nonneg_left d hy)).trans
      (by rw [← add_mul, e, one_mul])
  exact fun _ he => convexHull_min (fun p hp => s p hp) cv he

variable {A : Set Point} {h l u R : ℝ}

theorem best_le (zero : (0,0) ∈ A) (s : ∀ p ∈ A, sides h p) (hr : 0 ≤ R) :
    best A R ≤ min R h := by
  apply csSup_le
  · exact ⟨0,0,hr,subset_convexHull ℝ A zero⟩
  · rintro v ⟨r, e, hp⟩
    have t := carrySides s _ hp
    exact le_min (t.1.trans e) t.2

theorem lower_best (s : ∀ p ∈ A, sides h p) {r v : ℝ}
    (hr : r ≤ R) (hp : (r,v) ∈ convexHull ℝ A) : v ≤ best A R := by
  apply le_csSup _ (show v ∈ vals A R from ⟨r,hr,hp⟩)
  refine ⟨h, ?_⟩
  rintro w ⟨t, -, hw⟩
  exact (carrySides s _ hw).2

theorem diagonal (zero : (0,0) ∈ A) (pt : (l,l) ∈ A) (hr : 0 ≤ R) (hl : R ≤ l) :
    (R,R) ∈ convexHull ℝ A := by
  rcases hr.eq_or_lt with e|h
  · rw [← e]
    exact subset_convexHull ℝ A zero
  have p := h.trans_le hl
  have a : 0 ≤ 1 - R/l := sub_nonneg.mpr ((div_le_one p).mpr hl)
  have m := convex_convexHull ℝ A (subset_convexHull ℝ A zero)
    (subset_convexHull ℝ A pt) a (div_nonneg hr p.le) (sub_add_cancel _ _)
  convert m using 1
  ext <;> simp [div_mul_cancel₀ _ p.ne']

/-- A strict inequality along the zero set becomes a single affine penalty
on the entire compact set, with no bounded-cardinality restriction on mixing. -/
theorem penalty {b g : Point → ℝ} (hc : IsCompact A)
    (cb : Continuous b) (cg : Continuous g) (ng : ∀ p ∈ A, 0 ≤ g p)
    (hs : ∀ p ∈ A, g p = 0 → b p < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ p ∈ A, b p ≤ t * g p := by
  let B := A ∩ {p | 0 ≤ b p}
  have pos (p) (hp : p ∈ B) : 0 < g p :=
    (ng p hp.1).lt_of_ne' (fun h => (not_le_of_gt (hs p hp.1 h)) hp.2)
  by_cases e : B.Nonempty
  · have c : IsCompact B := hc.inter_right (isClosed_le continuous_const cb)
    obtain ⟨z, hz, maxz⟩ := c.exists_isMaxOn e
      (cb.continuousOn.div cg.continuousOn (fun p hp => (pos p hp).ne'))
    have nn : 0 ≤ b z / g z := div_nonneg hz.2 (pos z hz).le
    refine ⟨_,nn,fun p hp => ?_⟩
    by_cases hb : 0 ≤ b p
    · exact (div_le_iff₀ (pos p ⟨hp,hb⟩)).mp (maxz (show p ∈ B from ⟨hp,hb⟩))
    · exact (le_of_not_ge hb).trans (mul_nonneg nn (ng p hp))
  · exact ⟨0,le_rfl,fun p hp => by
      rw [zero_mul]
      exact le_of_not_ge (fun hb => e ⟨p,hp,hb⟩)⟩

theorem open_interval (hc : IsCompact A) (zero : (0,0) ∈ A)
    (lo : (l,l) ∈ A) (hi : (u,h) ∈ A)
    (s : ∀ p ∈ A, sides h p)
    (left : ∀ p ∈ A, p.2 = p.1 → p.1 ≤ l)
    (right : ∀ p ∈ A, p.2 = h → u ≤ p.1) (hr : 0 ≤ R) :
    best A R < min R h ↔ l < R ∧ R < u := by
  constructor
  · intro lt
    constructor
    · apply lt_of_not_ge
      intro le
      exact (not_le_of_gt lt) ((min_le_left _ _).trans
        (lower_best s le_rfl (diagonal zero lo hr le)))
    · apply lt_of_not_ge
      intro le
      exact (not_le_of_gt lt) ((min_le_right _ _).trans
        (lower_best s le (subset_convexHull ℝ A hi)))
  rintro ⟨a,b⟩
  have ne : (vals A R).Nonempty := ⟨0,0,hr,subset_convexHull ℝ A zero⟩
  apply lt_min
  · obtain ⟨t,ht,he⟩ := penalty (b := fun p => p.1-(l+R)/2)
      (g := fun p => p.1-p.2) hc (by fun_prop) (by fun_prop)
      (fun p hp => sub_nonneg.mpr (s p hp).1) (by
        intro p hp eq
        have := left p hp (sub_eq_zero.mp eq).symm
        linarith)
    have aff := carry (b := fun p => p.1-(l+R)/2 - t*(p.1-p.2))
      (A := A) (fun p hp => sub_nonpos.mpr (he p hp)) (by
        intro p q x y e
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [show y = 1-x by linarith]
        ring)
    have p : 0 < 1+t := by linarith
    refine lt_of_le_of_lt (b := R - (R-l)/2/(1+t)) (csSup_le ne ?_) (by
      exact sub_lt_self _ (div_pos (half_pos (sub_pos.mpr a)) p))
    rintro v ⟨r,er,hp⟩
    have e := aff _ hp
    have d := (carrySides s _ hp).1
    change r-(l+R)/2 - t*(r-v) ≤ 0 at e
    change v ≤ r at d
    rw [le_sub_comm, div_le_iff₀ p]
    linarith [mul_le_mul_of_nonneg_left er ht]
  · obtain ⟨t,ht,he⟩ := penalty (b := fun p => (u+R)/2-p.1)
      (g := fun p => h-p.2) hc (by fun_prop) (by fun_prop)
      (fun p hp => sub_nonneg.mpr (s p hp).2) (by
        intro p hp eq
        have := right p hp (sub_eq_zero.mp eq).symm
        linarith)
    have aff := carry (b := fun p => (u+R)/2-p.1 - t*(h-p.2))
      (A := A) (fun p hp => sub_nonpos.mpr (he p hp)) (by
        intro p q x y e
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [show y = 1-x by linarith]
        ring)
    have p : 0 < 1+t := by linarith
    refine lt_of_le_of_lt (b := h - (u-R)/2/(1+t)) (csSup_le ne ?_) (by
      exact sub_lt_self _ (div_pos (half_pos (sub_pos.mpr b)) p))
    rintro v ⟨r,er,hp⟩
    have e := aff _ hp
    have d := (carrySides s _ hp).2
    change (u+R)/2-r - t*(h-v) ≤ 0 at e
    change v ≤ h at d
    rw [le_sub_comm, div_le_iff₀ p]
    linarith

end DelayedInformation

import Region

/-! A budgeted linear objective in the plane needs only two points.
Construct an affine supporting bound from secant slopes. -/
noncomputable section
namespace DelayedInformation

def blend (a b : Point) (t : ℝ) : Point := t • a + (1-t) • b

theorem secants {A : Set Point} {R v : ℝ} (hr : 0 < R) (zero : (0,0) ∈ A)
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ t ∈ Set.Icc (0:ℝ) 1,
      t*a.1 + (1-t)*b.1 ≤ R → t*a.2 + (1-t)*b.2 ≤ v) :
    best A R ≤ v := by
  have l (x : Point) (hx : x ∈ A) (u : x.1 ≤ R) : x.2 ≤ v := by
    simpa using h x hx x hx 0 (by simp) (by simpa)
  let S := {w : ℝ | w = 0 ∨ ∃ y ∈ A, R < y.1 ∧ w = (y.2-v)/(y.1-R)}
  have ne : (0:ℝ) ∈ S := Or.inl rfl
  have up (x : Point) (hx : x ∈ A) (u : x.1 < R) : (v-x.2)/(R-x.1) ∈ upperBounds S := by
    rintro _ (rfl|⟨y,hy,w,rfl⟩)
    · exact div_nonneg (sub_nonneg.mpr (l x hx u.le)) (sub_nonneg.mpr u.le)
    have a := sub_pos.mpr (u.trans w)
    let t := (y.1-R)/(y.1-x.1)
    have ht : t ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr w.le) a.le,(div_le_one a).mpr (by linarith)⟩
    have e : t * (y.1-x.1) = y.1-R := div_mul_cancel₀ _ a.ne'
    have z := h x hx y hy t ht (by linarith only [e])
    have d := mul_le_mul_of_nonneg_right z a.le
    rw [div_le_div_iff₀ (sub_pos.mpr w) (sub_pos.mpr u)]
    linarith only [d,congrArg (fun r => r * x.2) e,congrArg (fun r => r * y.2) e]
  have bb : BddAbove S := ⟨_,up (0,0) zero hr⟩
  let c := sSup S
  have nc : 0 ≤ c := le_csSup bb ne
  have line (x : Point) (hx : x ∈ A) : x.2 - v - c*(x.1-R) ≤ 0 := by
    rcases lt_trichotomy x.1 R with a|a|a
    · have e : c ≤ (v-x.2)/(R-x.1) := csSup_le ⟨_,ne⟩ (up x hx a)
      linarith only [(le_div_iff₀ (sub_pos.mpr a)).mp e]
    · rw [a,sub_self,mul_zero,sub_zero]
      exact sub_nonpos.mpr (l _ hx a.le)
    · have e : (x.2-v)/(x.1-R) ≤ c := le_csSup bb (Or.inr ⟨x,hx,a,rfl⟩)
      linarith only [(div_le_iff₀ (sub_pos.mpr a)).mp e]
  have affine (p q : Point) (x y : ℝ) (e : x+y=1) :
      (x • p+y • q : Point).2 - v - c*((x • p+y • q : Point).1-R) =
      x*(p.2-v-c*(p.1-R)) + y*(q.2-v-c*(q.1-R)) := by
    change x*p.2+y*q.2-v-c*(x*p.1+y*q.1-R) = _
    rw [show y = 1-x by linarith]; ring
  apply csSup_le (show (vals A R).Nonempty from ⟨0,0,hr.le,subset_convexHull ℝ A zero⟩)
  rintro z ⟨r,hz,k⟩
  have e := carry (b:=fun p => p.2-v-c*(p.1-R)) line affine _ k
  change z-v-c*(r-R) ≤ 0 at e
  linarith only [e,mul_nonpos_of_nonneg_of_nonpos nc (sub_nonpos.mpr hz)]

theorem two_points {A : Set Point} {R : ℝ} (hr : 0 < R) (zero : (0,0) ∈ A) (compact : IsCompact A) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ t ∈ Set.Icc (0:ℝ) 1,
      t*a.1+(1-t)*b.1 ≤ R ∧ best A R ≤ t*a.2+(1-t)*b.2 := by
  let F := fun z : Point × Point × ℝ => blend z.1 z.2.1 z.2.2
  have cf : Continuous F := by unfold F blend; fun_prop
  let D := (A ×ˢ (A ×ˢ Set.Icc (0:ℝ) 1)) ∩ {z | (F z).1 ≤ R}
  have hd : IsCompact D := (compact.prod (compact.prod isCompact_Icc)).inter_right
    (isClosed_le cf.fst continuous_const)
  have ne : D.Nonempty := ⟨((0,0),(0,0),0),⟨zero,zero,by simp⟩,
    by change (0:ℝ)*0+(1-0)*0 ≤ R; simpa using hr.le⟩
  obtain ⟨⟨a,b,t⟩,⟨⟨ha,hb,ht⟩,he⟩,maximal⟩ := hd.exists_isMaxOn ne cf.snd.continuousOn
  refine ⟨a,ha,b,hb,t,ht,he,secants hr zero ?_⟩
  intro p hp q hq u hu e
  exact maximal (show (p,q,u) ∈ D from ⟨⟨hp,hq,hu⟩,e⟩)

#print axioms two_points
end DelayedInformation

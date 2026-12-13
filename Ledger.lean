import DelayedInformation

/-! Residual balances with a common memory bank. Events are numbered from
zero. The cut q t precedes event t. Admissions can be cleared immediately. -/
noncomputable section
open Finset
namespace DelayedInformation.Ledger

def cleared (a q : ℕ → ℝ) (t : ℕ) := q t + a t - q (t+1)

structure Valid (T : ℕ) (room a q : ℕ → ℝ) : Prop where
  start : q 0 = 0
  last : q T = 0
  nonneg : ∀ t ≤ T, 0 ≤ q t
  fits : ∀ t < T, q (t+1) ≤ room t
  paid : ∀ t < T, 0 ≤ cleared a q t

def cost (T : ℕ) (c h a q : ℕ → ℝ) :=
  ∑ t ∈ range T, (c t * cleared a q t + h t * q (t+1))

/-- Unspent part of the removed admissions. -/
def removed (q a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => min (q (t+1)) (removed q a b t + (a t - b t))

variable {T : ℕ} {room a b q : ℕ → ℝ}

theorem removed_bounds (v : Valid T room a q) (le : ∀ t, b t ≤ a t) :
    ∀ t ≤ T, 0 ≤ removed q a b t ∧ removed q a b t ≤ q t := by
  intro t ht
  induction t with
  | zero => simp [removed,v.start]
  | succ t ih =>
    rw [removed]
    exact ⟨le_min (v.nonneg _ ht)
      (add_nonneg (ih (by omega)).1 (sub_nonneg.mpr (le t))),min_le_left _ _⟩

theorem shrink (v : Valid T room a q) (le : ∀ t, b t ≤ a t)
    (nn : ∀ t, 0 ≤ b t) :
    let r := fun t => q t - removed q a b t
    Valid T room b r ∧ (∀ t ≤ T, r t ≤ q t) ∧
      ∀ t < T, cleared b r t ≤ cleared a q t := by
  let r := fun t => q t - removed q a b t
  have h := removed_bounds v le
  have l (t) (ht : t ≤ T) : r t ≤ q t := sub_le_self _ (h _ ht).1
  have p (t) (ht : t ≤ T) : 0 ≤ r t := sub_nonneg.mpr (h _ ht).2
  refine ⟨⟨by simp [removed,v.start],le_antisymm ((l _ le_rfl).trans v.last.le) (p _ le_rfl),
    p,fun t ht => (l _ ht).trans (v.fits t ht),?_⟩,l,?_⟩
  · intro t ht
    have z := add_nonneg (p t ht.le) (nn t)
    have w := v.paid t ht
    unfold cleared at *
    unfold r at z
    simp only [removed]
    rcases le_total (q (t+1)) (removed q a b t + (a t - b t)) with d|d
    · rw [min_eq_left d]; linarith only [z]
    · rw [min_eq_right d]; linarith only [w]
  · intro t _
    unfold cleared
    simp only [removed]
    linarith only [min_le_right (q (t+1)) (removed q a b t + (a t-b t))]

theorem saving (v : Valid T room a q) (le : ∀ t, b t ≤ a t)
    (nn : ∀ t, 0 ≤ b t) (c h w : ℕ → ℝ)
    (hh : ∀ t < T, 0 ≤ h t) (wc : ∀ t < T, w t ≤ c t)
    (mono : ∀ t < T, w t ≤ w (t+1)) :
    ∃ r, Valid T room b r ∧ cost T c h b r + ∑ t ∈ range T, w t * (a t-b t) ≤
      cost T c h a q := by
  let r := fun t => q t - removed q a b t
  obtain ⟨vr,hr,cl⟩ := shrink v le nn
  refine ⟨r,vr,?_⟩
  have r0 : r 0 = 0 := vr.start
  have rT : r T = 0 := vr.last
  have eq : ∑ t ∈ range T, (w (t+1)*(q (t+1)-r (t+1)) - w t*(q t-r t)) = 0 := by
    simpa [v.last,v.start,r0,rT] using sum_range_sub (fun t => w t*(q t-r t)) T
  unfold cost
  conv_rhs => rw [← add_zero (∑ t ∈ range T, _),← eq]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  have u := mem_range.mp ht
  have j : r (t+1) ≤ q (t+1) := hr _ u
  have k : cleared b r t ≤ cleared a q t := cl _ u
  have x := mul_le_mul_of_nonneg_right (wc _ u) (sub_nonneg.mpr k)
  have y := mul_le_mul_of_nonneg_right (mono _ u) (sub_nonneg.mpr j)
  unfold cleared at x ⊢
  linarith only [x,y,mul_le_mul_of_nonneg_left j (hh _ u)]

theorem immediate (v : Valid T room b q) (le : ∀ t, b t ≤ a t) (c h : ℕ → ℝ) :
    Valid T room a q ∧ cost T c h a q = cost T c h b q + ∑ t ∈ range T, c t * (a t-b t) := by
  refine ⟨⟨v.start,v.last,v.nonneg,v.fits,fun t ht =>
    (v.paid _ ht).trans (sub_le_sub (add_le_add_left (le t) (q t)) (le_refl (q (t+1))))⟩,?_⟩
  unfold cost
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  unfold cleared
  ring

#print axioms saving
#print axioms immediate
end DelayedInformation.Ledger

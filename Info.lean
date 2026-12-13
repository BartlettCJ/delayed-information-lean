import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite information from first principles. All logarithms are natural.
The two local inequalities carry their equality conditions. Zero cells
and unused labels are permitted. The input is restricted to its support.
-/
noncomputable section
open Finset Real
namespace DelayedInformation

variable {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] [DecidableEq Y]

structure Source (X : Type) [Fintype X] where
  p : X → ℝ
  pos : ∀ x, 0 < p x
  total : ∑ x, p x = 1

def Stoch (K : X → V → ℝ) : Prop := ∀ x, (∀ u, 0 ≤ K x u) ∧ ∑ u, K x u = 1

def cell (f : X → Y) (y : Y) := univ.filter fun x => f x = y

omit [Fintype Y] in
@[simp] theorem mem_cell {f : X → Y} {y : Y} {x : X} : x ∈ cell f y ↔ f x = y := by
  simp [cell]

theorem sum_cells (f : X → Y) (g : X → ℝ) :
    (∑ y, ∑ x ∈ cell f y, g x) = ∑ x, g x := by
  simp only [cell, sum_filter]
  rw [sum_comm]
  simp

variable (P : Source X) (f : X → Y) (K : X → V → ℝ)

def mass (y : Y) := ∑ x ∈ cell f y, P.p x
def joint (y : Y) (u : V) := ∑ x ∈ cell f y, P.p x * K x u
def out (u : V) := ∑ x, P.p x * K x u
def H := ∑ y, negMulLog (mass P f y)
def rate := (∑ u, negMulLog (out P K u)) - ∑ x, P.p x * ∑ u, negMulLog (K x u)
def residual := (∑ y, ∑ u, negMulLog (joint P f K y u)) - ∑ u, negMulLog (out P K u)
def value := H P f - residual P f K

def split (a b : ℝ) := negMulLog b - b / a * negMulLog a

theorem split_scale {a : ℝ} (ha : 0 < a) (b : ℝ) :
    split a b = a * negMulLog (b / a) := by
  have h := negMulLog_mul a (b/a)
  rw [mul_div_cancel₀ _ ha.ne'] at h
  unfold split
  linarith

theorem split_spec {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) :
    0 ≤ split a b ∧ (split a b = 0 ↔ b = 0 ∨ b = a) := by
  rcases hb.eq_or_lt with he|hb
  · subst b
    simp [split]
  rcases h.eq_or_lt with he|h
  · subst a
    simp [split, hb.ne']
  have lt : 0 < split a b := by
    rw [split_scale (hb.trans h), negMulLog_def]
    exact mul_pos (hb.trans h) (mul_pos_of_neg_of_neg
      (neg_neg_of_pos (div_pos hb (hb.trans h)))
      (log_neg (div_pos hb (hb.trans h)) ((div_lt_one (hb.trans h)).mpr h)))
  exact ⟨lt.le, iff_of_false lt.ne' (not_or.mpr ⟨hb.ne', h.ne⟩)⟩

theorem sum_div {I : Type} (s : Finset I) (w : I → ℝ) (a : ℝ) :
    (∑ i ∈ s, w i) / a = ∑ i ∈ s, w i / a := by
  simp only [div_eq_mul_inv, sum_mul]

theorem sum_split {I : Type} [Fintype I] (w : I → ℝ) (a : ℝ) (e : ∑ i, w i = a) :
    (∑ i, split a (w i)) = (∑ i, negMulLog (w i)) - negMulLog a := by
  simp only [split, sum_sub_distrib, ← sum_mul, ← sum_div, e]
  by_cases ha : a = 0
  · simp [ha]
  · simp [ha]

/-- Homogeneous form of strict Jensen. A fibre may be empty. -/
theorem local_gap (s : Finset X) (k : X → ℝ) (hk : ∀ x, 0 ≤ k x) :
    let g := split (∑ x ∈ s, P.p x) (∑ x ∈ s, P.p x * k x) -
      ∑ x ∈ s, P.p x * negMulLog (k x)
    0 ≤ g ∧ (g = 0 ↔ ∀ x ∈ s, ∀ z ∈ s, k x = k z) := by
  dsimp only
  rcases s.eq_empty_or_nonempty with he|hne
  · simp [he, split]
  let a := ∑ x ∈ s, P.p x
  have ha : 0 < a := sum_pos (fun x _ => P.pos x) hne
  let w := fun x => P.p x / a
  have hw : ∀ x ∈ s, 0 < w x := fun x _ => div_pos (P.pos x) ha
  have ht : ∑ x ∈ s, w x = 1 := by
    dsimp [w]
    rw [← sum_div]
    exact div_self ha.ne'
  have hs : ∀ x ∈ s, k x ∈ Set.Ici (0:ℝ) := fun x _ => hk x
  have j := strictConcaveOn_negMulLog.concaveOn.le_map_sum
    (fun x h => (hw x h).le) ht hs
  have je := strictConcaveOn_negMulLog.map_sum_eq_iff hw ht hs
  have scal (l : X → ℝ) :
      (∑ x ∈ s, w x • l x) = (∑ x ∈ s, P.p x * l x) / a := by
    simp only [w, smul_eq_mul, div_mul_eq_mul_div, sum_div]
  rw [scal k, scal (fun x => negMulLog (k x))] at j
  rw [split_scale ha, sub_nonneg, sub_eq_zero, mul_comm a, ← div_le_iff₀ ha,
      ← eq_div_iff ha.ne']
  refine ⟨j, ?_⟩
  rw [← scal k, ← scal (fun x => negMulLog (k x)), je]
  constructor
  · intro h x hx z hz
    exact (h x hx).trans (h z hz).symm
  · intro h x hx
    have c : (∑ z ∈ s, w z • k z) = ∑ z ∈ s, w z • k x := by
      exact sum_congr rfl (fun z hz => by rw [h z hz x hx])
    rw [c, ← sum_smul, ht, one_smul]

end DelayedInformation

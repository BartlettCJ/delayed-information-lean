import Seal
import PackEntropy
import BundleMix

/-! A componentwise front at each live width with a joint residual
table. Constants depend only on the one-letter data and rate point. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {J Y : Type} [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
    {W E : J → Type} [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
    (Q : ∀ j, Source (W j)) (a : ∀ j, W j → E j) (b : (∀ j, W j) → Y)

def headroom := ∑ j, overhead √(variance (Q j) (a j))

omit [DecidableEq J] [∀ j, DecidableEq (W j)] in
theorem headroom_nn : 0 ≤ headroom Q a :=
  sum_nonneg fun _ _ => by unfold overhead; have := log2_pos; positivity

omit [DecidableEq J] [∀ j, DecidableEq (W j)] in
theorem headroom_le (n : ℕ) :
    ∑ i, overhead √(variance (blocks Q n i) (repeatMap (a i) n)) ≤ (√(n:ℝ)+1)*headroom Q a := by
  unfold headroom
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  change overhead √(variance (iid (Q i) n) _) ≤ _
  rw [visible_spread]
  unfold overhead
  linarith only [mul_nonneg (sqrt_nonneg (n:ℝ)) log2_pos.le,sqrt_nonneg (n:ℝ),
    sqrt_nonneg (variance (Q i) (a i))]

omit [∀ j, DecidableEq (W j)] in
set_option maxHeartbeats 800000 in
theorem from_bundle {n : ℕ} {p : Point} {ε C : ℝ}
    (room : p.1 ≤ componentH Q a) (g : Bundle Q a b n p ε)
    (l : ε + (√(n:ℝ)+1)*headroom Q a ≤ C) (q : ε + 2*log 2 ≤ C) :
    gateCodes (independent (blocks Q n)) (productInputs a n)
      (observe n b) (component a n) (n*p.1) (n*componentH Q a)
      (n*(p.1-p.2)) C C C := by
  let s := fun i => (n:ℝ)*H (Q i) (a i)
  let R := (n:ℝ)*p.1
  let S := (n:ℝ)*componentH Q a
  let x := fun i => repeatMap (a i) n
  have rs : R ≤ S := mul_le_mul_of_nonneg_left room (Nat.cast_nonneg _)
  have u : Widths g.r s R S :=
    ⟨g.lo,g.hi,g.fit,by unfold S componentH s; rw [mul_sum]⟩
  have read (i z w) (h : x i z = x i w) : g.idx i z = g.idx i w :=
    g.read i z w (fun j => congrFun h j)
  let A := Widths.tablesLaw (fun i => Block n (E i)) s
  let f := fun t => Widths.front x g.idx read u t
  refine finish_front _ _ _ _ A f (collect g.idx) ?_ ?_ ?_ (Widths.terminal_cap u g.idx (blocks Q n))
    g.score (le_trans (add_le_add le_rfl (headroom_le Q a n)) l) q
  · intro t v lo hi
    let fields := Widths.fields g.r s R S x g.idx t v
    refine ⟨_,inferInstance,fields,?_,Widths.pack_eq u x g.idx t lo hi⟩
    intro i z w e
    obtain ⟨a',b'⟩ := u.between lo hi i
    have k : x i z = x i w := funext e
    exact (before_eq (x i) (g.idx i) (t i) a' b' z w).mpr ⟨by rw [k],read i z w k⟩
  · intro v lo hi
    exact Widths.packed_entropy u x g.idx read (blocks Q n)
      (fun i => (repeat_entropy _ _ _).symm) lo hi
  exact fun t => Widths.fields_last u x g.idx t rs

#print axioms from_bundle
end DelayedInformation.Blocks

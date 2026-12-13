import HalvesInfo
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {J : Type} [Fintype J] [DecidableEq J] {W : J → Type} [∀ i, Fintype (W i)]
    (Q : ∀ i, Source (W i)) {n m : ℕ}
    {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq D]
    (f : ArrayX n W → A) (g : ArrayX m W → B) (u : ArrayX (n+m) W → D)


variable {Y : Type} [Fintype Y] [DecidableEq Y] (b : (∀ j, W j) → Y)

omit [Fintype A] [Fintype B] [Fintype D] [Fintype Y] in
theorem halves_mismatch (eq : ∀ x z, u x = u z ↔ halvesMap f g x = halvesMap f g z)
    (k l r : ℝ) :
    mismatch (independent (blocks Q (n+m))) (observe (n+m) b) u r ≤
      mismatch (independent (blocks Q n)) (observe n b) f k +
      mismatch (independent (blocks Q m)) (observe m b) g l + |k+l-r| := by
  let V := independent (blocks Q (n+m))
  let X := independent (blocks Q n)
  let Z := independent (blocks Q m)
  have e (x z) : observe (n+m) b x = observe (n+m) b z ↔
      halvesMap (observe n b) (observe m b) x = halvesMap (observe n b) (observe m b) z :=
    (Fin.appendEquiv n m).symm.injective.eq_iff.symm
  have h (x z) : (u &ₘ observe (n+m) b) x = (u &ₘ observe (n+m) b) z ↔
      halvesMap (f &ₘ observe n b) (g &ₘ observe m b) x =
      halvesMap (f &ₘ observe n b) (g &ₘ observe m b) z := by
    simp only [pair,Prod.mk.injEq,eq,e,halvesMap]
    exact and_and_and_comm
  have ci_eqn (x) : ci V u (observe (n+m) b) x =
      ci X f (observe n b) (halves n m W x).1 + ci Z g (observe m b) (halves n m W x).2 := by
    unfold V X Z
    rw [ci_eq,ci_eq,ci_eq,halves_info Q _ _ _ h,halves_info Q _ _ _ e]
    ring
  let w := fun x z => |ci X f (observe n b) x - k| + |ci Z g (observe m b) z - l| + |k+l-r|
  apply le_trans (b := avg V (fun x => w (halves n m W x).1 (halves n m W x).2))
  · apply avg_le
    intro x
    rw [ci_eqn]
    have a (s t : ℝ) : |s+t-r| ≤ |s-k| + |t-l| + |k+l-r| := by
      rw [show s+t-r = (s-k+(t-l))+(k+l-r) by ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    exact a _ _
  unfold V
  rw [halves_average Q w]
  unfold w
  simp only [avg_add,avg_const]
  exact le_rfl
end DelayedInformation.Blocks

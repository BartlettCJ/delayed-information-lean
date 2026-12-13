import Cover
import Slices

/-! Row inequality with a constant independent of the length. No products
of n small probabilities occur in the lower bound. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι]
variable {X V : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (V i)]
variable [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (V i)]
variable (P : ∀ i, Source (X i)) (n : ℕ)

abbrev Block (n : ℕ) (A : Type) := Fin n → A
abbrev ArrayX (n : ℕ) (X : ι → Type) := ∀ i, Block n (X i)

def blocks (i : ι) : Source (Block n (X i)) := independent (fun _ : Fin n => P i)
def letter (x : ArrayX n X) (k : Fin n) (i : ι) := x i k
def observe (f : (∀ i, X i) → Y) (x : ArrayX n X) (k : Fin n) := f (letter n x k)
def repeatLabel (g : ∀ i, X i → X i) (i : ι) (a : Block n (X i)) (k : Fin n) := g i (a k)
def others (i : ι) (v : ∀ j, X j) := ∏ j ∈ univ.erase i, (P j).p (v j)
def matchesAt (i : ι) (z : ArrayX n X) (k : Fin n) (v : ∀ j, X j) :=
  ∀ j, j ≠ i → z j k = v j

omit [∀ i, DecidableEq (X i)] in
theorem others_pos (i : ι) (v : ∀ j, X j) : 0 < others P i v :=
  prod_pos fun j _ => (P j).pos _

open scoped Classical in
theorem background (i : ι) (k : Fin n) (v : ∀ j, X j) :
    (∑ z, if matchesAt n i z k v then (independent (blocks P n)).p z else 0) =
      others P i v := by
  classical
  let q := fun j (a : Block n (X j)) =>
    if j ≠ i → a k = v j then (blocks P n j).p a else 0
  have one (z : ArrayX n X) :
      (if matchesAt n i z k v then (independent (blocks P n)).p z else 0) =
      ∏ j, q j (z j) := by
    simp only [q, Finset.prod_ite_zero,Finset.mem_univ,forall_true_left, matchesAt, independent]
  simp_rw [one]
  rw [← Fintype.prod_sum q, ← mul_prod_erase _ _ (mem_univ i)]
  have center : ∑ a, q i a = 1 := by simpa [q] using (blocks P n i).total
  rw [center,one_mul]
  refine prod_congr rfl fun j hj => ?_
  have he := (mem_erase.mp hj).1
  have h := average_coordinate (fun _ : Fin n => (P j).p) (fun _ => (P j).total)
    k (fun x => if x = v j then (1:ℝ) else 0)
  simpa [q,he,blocks,independent,mul_ite] using h

variable [∀ i, Nonempty (X i)] [Fintype Y] [DecidableEq Y]
variable (f : (∀ i, X i) → Y) (m : ∀ i, Block n (X i) → V i)

omit [Fintype ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [∀ i, Nonempty (X i)] [Fintype Y] [DecidableEq Y] in
theorem letter_hit (i : ι) (z : ArrayX n X) (k : Fin n) (v : ∀ j, X j)
    (h : matchesAt n i z k v) (a : Block n (X i)) :
    letter n (Function.update z i a) k = Function.update v i (a k) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [letter]
  · simp [letter, Function.update_of_ne hj, h j hj]

/-- The row step of equation (10). Any single-letter
lower bound on the other-input masses works, simultaneously for all n. -/
theorem row_block (i : ι) {γ : ℝ} (hc : ∀ v, γ ≤ others P i v) :
    γ * cond (blocks P n i) (repeatLabel n (row f) i) (m i) ≤
      cond (independent (blocks P n)) (observe n f) (collect m) := by
  classical
  let I := Fin n × (∀ j, X j)
  let ent := fun (p : I) (a : Block n (X i)) => f (Function.update p.2 i (a p.1))
  let y := fun (z : ArrayX n X) (a : Block n (X i)) => observe n f (Function.update z i a)
  let hit := fun (z : ArrayX n X) (p : I) => matchesAt n i z p.1 p.2
  apply le_trans _ (slice_bound (blocks P n) (observe n f) m i)
  apply fractional (blocks P n i) (independent (blocks P n)) _ y ent univ hit _ _ (m i)
  · intro x w _ e
    funext k
    exact (row_iff f i _ _).mpr fun v => e (k,v) (mem_univ _)
  · intro p _
    exact (hc p.2).trans_eq (background P n i p.1 p.2).symm
  · intro p _ z hz a b he
    have u := congrFun he p.1
    change f (letter n (Function.update z i a) p.1) = f (letter n (Function.update z i b) p.1) at u
    rw [letter_hit n i z _ _ hz, letter_hit n i z _ _ hz] at u
    exact u

#print axioms row_block
end DelayedInformation.Blocks

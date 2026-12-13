import Factored

/-! A job with independent components and a common observation.
Each component sees only its own visible part. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {J Y : Type} [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
    {W E : J → Type} [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
    (Q : ∀ j, Source (W j)) (a : ∀ j, W j → E j) (b : (∀ j, W j) → Y)

def access (j : J) (u v : W j) := a j u = a j v

def component (n : ℕ) : Gate (ArrayX n W) := fun _ u =>
  ∃ (V : J → Type) (_ : ∀ j, Fintype (V j)) (f : ∀ j, Block n (W j) → V j),
    observes (access a) f ∧ ∀ z w, u z = u w ↔ collect f z = collect f w

def productInputs (n : ℕ) := collect (fun j => repeatMap (a j) n)

def componentSet := convexHull ℝ (allowed Q b (access a))
def componentH := ∑ j, H (Q j) (a j)

omit [∀ j, DecidableEq (W j)] in
theorem component_entropy (m n : ℕ) :
    H (independent (blocks Q (m*n))) (productInputs a (m*n)) = m*(n*componentH Q a) := by
  unfold productInputs componentH
  rw [collect_H,mul_sum,mul_sum]
  exact sum_congr rfl fun j _ => (repeat_entropy (Q j) (a j) (m*n)).trans (count_mul _ _ _)

omit [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)] in
theorem component_output (m n : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (u : ArrayX (m*n) W → V) (e : component a (m*n) V u) :
    ∃ p ∈ componentSet Q a b, p.2 ≤ p.1 ∧ m*(n*p.1) = H (independent (blocks Q (m*n))) u ∧
      H (independent (blocks Q (m*n))) u -
        cond (independent (blocks Q (m*n))) u (observe (m*n) b) ≤ m*(n*p.2) := by
  classical
  obtain ⟨_,_,f,h,l⟩ := e
  obtain ⟨p,hp,x,y⟩ := hull_encoder Q b (access a) f (fun _ _ => rfl) h
  have g := (carrySides (allowed_sides Q b (access a)) _ hp).1
  refine ⟨p,hp,g,?_,?_⟩
  · rw [sameH _ u (collect f) l,← count_mul]
    exact x
  rw [mutual_symm,cond_equiv _ _ (collect f) l,← count_mul]
  exact y

#print axioms component_output
end DelayedInformation.Blocks

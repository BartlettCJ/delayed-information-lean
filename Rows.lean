import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic

/-!
The two support arguments in Theorem 9. Each input alphabet is restricted to
its support. The full product is available. A local kernel is specified here
by its support; no counting or entropy approximation occurs.
-/
namespace DelayedInformation

variable {ι Y : Type} [DecidableEq ι] {X V : ι → Type}
variable (f : (∀ i, X i) → Y) (K : ∀ i, X i → V i → Prop)

def allows (x : ∀ i, X i) (u : ∀ i, V i) : Prop := ∀ j, K j (x j) (u j)

def recoverable : Prop :=
  ∀ x y u, allows K x u → allows K y u → f x = f y

def sameRow (i : ι) (a b : X i) : Prop :=
  ∀ x, f (Function.update x i a) = f (Function.update x i b)

theorem row_criterion [Fintype ι] (live : ∀ i a, ∃ v, K i a v) :
    recoverable f K ↔ ∀ i a b v, K i a v → K i b v → sameRow f i a b := by
  constructor
  · intro h i a b v ha hb x
    choose u hu using fun j => live j (x j)
    apply h _ _ (Function.update u i v)
    · intro j
      by_cases hj : j = i
      · subst j
        simpa using ha
      · simpa [Function.update_of_ne hj] using hu j
    · intro j
      by_cases hj : j = i
      · subst j
        simpa using hb
      · simpa [Function.update_of_ne hj] using hu j
  · intro h x y u hx hy
    have step (s : Finset ι) : ∀ w, allows K w u → (∀ j, j ∉ s → w j = y j) →
        f w = f y := by
      induction s using Finset.induction_on with
      | empty =>
        intro w _ eq
        rw [show w = y from funext (fun j => eq j (by simp))]
      | @insert i s _ ih =>
        intro w hw eq
        have he := h i (w i) (y i) (u i) (hw i) (hy i) w
        have first : f w = f (Function.update w i (y i)) := by simpa using he
        rw [first]
        apply ih
        · intro j
          by_cases hj : j = i
          · subst j
            simpa using hy i
          · simpa [Function.update_of_ne hj] using hw j
        · intro j hj
          by_cases hji : j = i
          · subst j
            simp
          · rw [Function.update_of_ne hji]
            exact eq j (by simp [hji, hj])
    exact step Finset.univ x hx (by simp)

-- One link joins letters that can occur with the same output.
def link (i : ι) (a b : X i) : Prop :=
  ∃ x y, x i = a ∧ y i = b ∧ f x = f y

omit [DecidableEq ι] in
theorem component_criterion {B : Type} (i : ι) (kernel : X i → B) :
    (∀ x y, f x = f y → kernel (x i) = kernel (y i)) ↔
    ∀ a b, Relation.EqvGen (link f i) a b → kernel a = kernel b := by
  constructor
  · intro h a b path
    induction path with
    | rel a b hab =>
      obtain ⟨x, y, rfl, rfl, eq⟩ := hab
      exact h x y eq
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ p q => exact p.trans q
  · intro h x y eq
    exact h _ _ (.rel _ _ ⟨x, y, rfl, rfl, eq⟩)

#print axioms row_criterion
#print axioms component_criterion
end DelayedInformation

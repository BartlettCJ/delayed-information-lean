import Bundle
import HalvesMismatch

/-! Concatenate the terminal indices before allocating spare live bits. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {J Y : Type} [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
    {W E : J → Type} [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
    (Q : ∀ j, Source (W j)) (a : ∀ j, W j → E j) (b : (∀ j, W j) → Y)

variable {n m : ℕ} {p q : Point} {ε δ : ℝ}

omit [Fintype Y] [∀ j, DecidableEq (W j)] in
theorem bundle_add (u : Bundle Q a b n p ε) (v : Bundle Q a b m q δ)
    (z : Point) (l : n*p.1 + m*q.1 ≤ (n+m:ℕ)*z.1) :
    Nonempty (Bundle Q a b (n+m) z (ε + δ +
      ((n+m:ℕ)*z.1 - (n*p.1+m*q.1)) +
      |n*(p.1-p.2)+m*(q.1-q.2)-(n+m:ℕ)*(z.1-z.2)|)) := by
  let r := fun i => u.r i + v.r i
  have e (i) : Nonempty ((Reg (u.r i) × Reg (v.r i)) ↪ Reg (r i)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Reg,Fintype.card_prod,Fintype.card_fin]
    exact states_mul (u.lo i) (v.lo i) le_rfl
  let j := fun i => Classical.choice (e i)
  let f := fun i (w : Block (n+m) (W i)) =>
    j i (u.idx i ((Fin.appendEquiv n m).symm w).1,v.idx i ((Fin.appendEquiv n m).symm w).2)
  have eq (w t) : collect f w = collect f t ↔
      halvesMap (collect u.idx) (collect v.idx) w = halvesMap (collect u.idx) (collect v.idx) t := by
    simp only [halvesMap,collect,f,funext_iff,(j _).injective.eq_iff,
      Prod.mk.injEq,forall_and,halves]
    rfl
  refine ⟨r,fun i => add_nonneg (u.lo i) (v.lo i),?_,?_,f,?_,?_⟩
  · intro i
    rw [Nat.cast_add,add_mul]
    exact add_le_add (u.hi i) (v.hi i)
  · unfold r
    rw [sum_add_distrib]
    exact (add_le_add u.fit v.fit).trans l
  · intro i x y h
    apply congrArg (j i)
    apply Prod.ext
    · exact u.read i _ _ (fun t => h (Fin.castAdd m t))
    exact v.read i _ _ (fun t => h (Fin.natAdd n t))
  · have d := halves_mismatch Q _ _ _ b eq (n*(p.1-p.2)) (m*(q.1-q.2)) ((n+m:ℕ)*(z.1-z.2))
    have k := sameH (independent (blocks Q (n+m))) _ _ eq
    rw [k]
    unfold halvesMap
    rw [halves_H]
    linarith only [d,u.score,v.score]
end DelayedInformation.Blocks

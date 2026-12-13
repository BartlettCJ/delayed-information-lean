import Operational
import Design
import Mathlib.Algebra.BigOperators.Fin

/-! Deterministic concatenation under an integer state budget. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq C] [DecidableEq D]

theorem cross_H (P : Source A) (Q : Source B) (f : A → C) (g : B → D) :
    H (cross P Q) (fun z => (f z.1,g z.2)) = H P f + H Q g := by
  have h (u : C) (v : D) : mass (cross P Q) (fun z => (f z.1,g z.2)) (u,v) =
      mass P f u * mass Q g v := by
    simp only [mass,cell,sum_filter,Fintype.sum_prod_type,cross,Prod.mk.injEq,
      sum_mul,mul_sum,ite_mul,zero_mul,mul_ite,mul_zero,ite_and,ite_sum_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro a _
    split_ifs <;> rfl
  unfold H
  rw [Fintype.sum_prod_type]
  simp_rw [h,negMulLog_mul]
  simp only [sum_add_distrib,← sum_mul,← mul_sum,mass_total,one_mul,mul_one,add_comm]

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
    {X : ι → Type} [∀ i, Fintype (X i)] (P : ∀ i, Source (X i))
    (f : (∀ i, X i) → Y) {n m : ℕ}

def halves (n m : ℕ) (X : ι → Type) :
    ArrayX (n+m) X ≃ ArrayX n X × ArrayX m X where
  toFun x := (fun i => ((Fin.appendEquiv n m).symm (x i)).1,
              fun i => ((Fin.appendEquiv n m).symm (x i)).2)
  invFun z i := (Fin.appendEquiv n m) (z.1 i,z.2 i)
  left_inv x := funext fun i => (Fin.appendEquiv n m).apply_symm_apply (x i)
  right_inv z := by simp

theorem halves_H (f : ArrayX n X → C) (g : ArrayX m X → D) :
    H (independent (blocks P (n+m)))
      (fun x => (f (halves n m X x).1,g (halves n m X x).2)) =
    H (independent (blocks P n)) f + H (independent (blocks P m)) g := by
  rw [← cross_H]
  unfold H
  apply sum_congr rfl
  intro v _
  congr 1
  simp only [mass,cell,sum_filter]
  apply Fintype.sum_equiv (halves n m X)
  intro x
  apply if_congr Iff.rfl _ rfl
  change (∏ i, ∏ j : Fin (n+m), (P i).p (x i j)) = _
  simp only [Fin.prod_univ_add,prod_mul_distrib]
  rfl

theorem halves_gain (a : ArrayX n X → C) (b : ArrayX m X → D) :
    let g := fun x => (a (halves n m X x).1,b (halves n m X x).2)
    cond (independent (blocks P (n+m))) (observe (n+m) f) g =
    cond (independent (blocks P n)) (observe n f) a +
      cond (independent (blocks P m)) (observe m f) b := by
  intro g
  have o (x : ArrayX (n+m) X) : (Fin.appendEquiv n m).symm (observe (n+m) f x) =
      (observe n f (halves n m X x).1,observe m f (halves n m X x).2) := rfl
  unfold cond
  have e : H (independent (blocks P (n+m))) (observe (n+m) f &ₘ g) =
      H (independent (blocks P n)) (observe n f &ₘ a) +
      H (independent (blocks P m)) (observe m f &ₘ b) := by
    rw [← halves_H]
    apply sameH
    intro x z
    simp only [pair,g,Prod.mk.injEq]
    have eq : (observe (n+m) f x = observe (n+m) f z) ↔
        (Fin.appendEquiv n m).symm (observe (n+m) f x) = (Fin.appendEquiv n m).symm (observe (n+m) f z) :=
      (Fin.appendEquiv n m).symm.injective.eq_iff.symm
    rw [eq,o,o,Prod.mk.injEq]
    exact and_and_and_comm
  rw [e]
  unfold g
  rw [halves_H P a b]
  ring

theorem concat (A B C : ℕ) (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : A*B ≤ C) :
    V P f n A + V P f m B ≤ V P f (n+m) C := by
  obtain ⟨d,a,ea⟩ := (best_separate (blocks P n) (observe n f) _ ha).1
  obtain ⟨e,b,eb⟩ := (best_separate (blocks P m) (observe m f) _ hb).1
  let g : Allocation ι C := ⟨fun i => d.size i * e.size i,fun i => mul_pos (d.pos i) (e.pos i),
    by rw [prod_mul_distrib]; exact (Nat.mul_le_mul d.fits e.fits).trans hc⟩
  let h := fun i (x : Block (n+m) (X i)) => finProdFinEquiv
    (a i ((Fin.appendEquiv n m).symm x).1,b i ((Fin.appendEquiv n m).symm x).2)
  let j := fun x => (collect a (halves n m X x).1,collect b (halves n m X x).2)
  have eq (x z) : collect h x = collect h z ↔ j x = j z := by
    simp only [funext_iff,collect,h,Equiv.apply_eq_iff_eq,Prod.mk.injEq,j,halves,
      Equiv.coe_fn_mk,forall_and]
  have w := feasible_le (blocks P (n+m)) (observe (n+m) f) g h
  have u : cond (independent (blocks P (n+m))) (observe (n+m) f) (collect h) =
      cond (independent (blocks P n)) (observe n f) (collect a) +
      cond (independent (blocks P m)) (observe m f) (collect b) :=
    (cond_equiv _ _ j eq).trans (halves_gain P f (collect a) (collect b))
  rw [u,output_entropy,Nat.cast_add] at w
  rw [output_entropy] at ea eb
  unfold V
  linarith only [w,ea,eb]

#print axioms concat
end DelayedInformation.Blocks

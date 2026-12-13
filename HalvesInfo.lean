import IndexScore

/-! Information adds pointwise under concatenation. The residual
deviation is therefore subadditive with an explicit rounding shift. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {J : Type} [Fintype J] [DecidableEq J] {W : J → Type} [∀ i, Fintype (W i)]
    (Q : ∀ i, Source (W i)) {n m : ℕ}
    {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq D]
    (f : ArrayX n W → A) (g : ArrayX m W → B) (u : ArrayX (n+m) W → D)


def halvesMap (x : ArrayX (n+m) W) := (f (halves n m W x).1,g (halves n m W x).2)

theorem halves_average (v : ArrayX n W → ArrayX m W → ℝ) :
    avg (independent (blocks Q (n+m))) (fun x => v (halves n m W x).1 (halves n m W x).2) =
    avg (independent (blocks Q n)) (fun x => avg (independent (blocks Q m)) (v x)) := by
  let R := independent (blocks Q n)
  let S := independent (blocks Q m)
  have e : avg (independent (blocks Q (n+m))) (fun x => v (halves n m W x).1 (halves n m W x).2) =
      avg (cross R S) (fun z => v z.1 z.2) := by
    apply Fintype.sum_equiv (halves n m W)
    intro x
    apply congrArg (· * v (halves n m W x).1 (halves n m W x).2)
    change (∏ i, ∏ k : Fin (n+m), (Q i).p (x i k)) =
      (∏ i, ∏ k : Fin n, (Q i).p (x i (Fin.castAdd m k))) *
      (∏ i, ∏ k : Fin m, (Q i).p (x i (Fin.natAdd n k)))
    simp only [Fin.prod_univ_add,prod_mul_distrib]
  rw [e,avg_cross]
  rfl

omit [Fintype A] [Fintype B] [Fintype D] in
theorem halves_info (eq : ∀ x z, u x = u z ↔ halvesMap f g x = halvesMap f g z)
    (x : ArrayX (n+m) W) :
    surprise (independent (blocks Q (n+m))) u x =
    surprise (independent (blocks Q n)) f (halves n m W x).1 +
    surprise (independent (blocks Q m)) g (halves n m W x).2 := by
  let R := independent (blocks Q n)
  let S := independent (blocks Q m)
  let z := halves n m W x
  have e : mass (independent (blocks Q (n+m))) u (u x) = mass R f (f z.1)*mass S g (g z.2) := by
    have h := halves_average Q (fun a b => if f a = f z.1 ∧ g b = g z.2 then 1 else 0)
    simp only [avg,ite_and,← ite_sum_zero,mul_ite,mul_one,mul_zero] at h
    simp only [mass,cell,sum_filter,eq,halvesMap,Prod.mk.injEq,ite_and]
    apply h.trans
    simp only [R,S,sum_mul,ite_mul,zero_mul]
  unfold surprise
  rw [e,log_mul (mass_here R f z.1).ne' (mass_here S g z.2).ne',neg_add]
end DelayedInformation.Blocks

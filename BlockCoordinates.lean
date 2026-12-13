import Tensor
import LowerReduction

/-! Two equivalent orientations of the independent input array. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
variable (P : ∀ i, Source (X i)) (n : ℕ)

def transposeX (X : ι → Type) : ArrayX n X ≃ Block n (∀ i, X i) where
  toFun x k i := x i k
  invFun z i k := z k i
  left_inv _ := rfl
  right_inv _ := rfl

omit [∀ i, Nonempty (X i)] in
theorem reindex (g : ArrayX n X → ℝ) :
    (∑ x, (independent (blocks P n)).p x * g x) =
      ∑ v, (independent (fun _ : Fin n => independent P)).p v * g ((transposeX n X).symm v) := by
  refine Fintype.sum_equiv (transposeX n X) _ _ (fun x => ?_)
  rw [Equiv.symm_apply_apply]
  congr 1
  change (∏ i, ∏ k, (P i).p (x i k)) = ∏ k, ∏ i, (P i).p (x i k)
  rw [prod_comm]

def atTime (k : Fin n) :
    Coordinate (independent (blocks P n)) (independent P) where
  read z i := z i k
  put z v := (transposeX n X).symm (Function.update (transposeX n X z) k v)
  read_put := by intro z v; funext i; simp [transposeX]
  average := by
    intro g
    rw [reindex,reindex P n g]
    simp only [Equiv.apply_symm_apply]
    exact fresh (fun _ : Fin n => independent P) k (fun v => g ((transposeX n X).symm v))

omit [∀ i, Nonempty (X i)] in
theorem off_time (k j : Fin n) (h : k ≠ j) (z : ArrayX n X) (v : ∀ i, X i) :
    (atTime P n k).read ((atTime P n j).put z v) = (atTime P n k).read z := by
  funext i
  simp [atTime, transposeX,Function.update_of_ne h]

omit [∀ i, Nonempty (X i)] in
theorem inj_time (z w : ArrayX n X)
    (h : ∀ k, (atTime P n k).read z = (atTime P n k).read w) : z = w :=
  funext fun i => funext fun k => congrFun (h k) i

omit [∀ i, Nonempty (X i)] in
theorem marginal_H {A : Type} [Fintype A] [DecidableEq A] (i : ι) (g : X i → A) :
    H (independent P) (fun x => g (x i)) = H (P i) g := by
  have eq (v : A) : mass (independent P) (fun x => g (x i)) v = mass (P i) g v := by
    have h := average_coordinate (fun j => (P j).p) (fun j => (P j).total) i
      (fun a => if g a = v then (1:ℝ) else 0)
    simpa only [mass,cell,sum_filter,mul_ite,mul_zero,mul_one,independent] using h
  exact sum_congr rfl (fun v _ => congrArg negMulLog (eq v))

omit [∀ i, Nonempty (X i)] in
theorem marginal_cond {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (i : ι) (a : X i → A) (b : X i → B) :
    cond (independent P) (fun x => a (x i)) (fun x => b (x i)) = cond (P i) a b :=
  congrArg₂ (· - ·) (marginal_H P i (a &ₘ b)) (marginal_H P i b)

variable (f : (∀ i, X i) → Y)

omit [Fintype ι] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem lift_path (i : ι) {a b : X i} (h : Relation.EqvGen (link f i) a b)
    (w z : ∀ i, X i) (hw : w i = a) (hz : z i = b) :
    Relation.EqvGen (edges (fun x => x i) f) w z := by
  induction h generalizing w z with
  | rel a b he =>
    obtain ⟨x,y,hx,hy,e⟩ := he
    exact .trans _ x _ (.rel w x (Or.inl (hw.trans hx.symm)))
      (.trans _ y _ (.rel x y (Or.inr e)) (.rel y z (Or.inl (hy.trans hz.symm))))
  | refl => exact .rel _ _ (Or.inl (hw.trans hz.symm))
  | symm _ _ _ ih => exact .symm _ _ (ih z w hz hw)
  | trans a b c _ _ u v =>
    let t := Function.update w i b
    have ht : t i = b := Function.update_self _ _ _
    exact .trans _ t _ (u w t hw ht) (v t z ht hz)

omit [∀ i, Fintype (X i)] [Fintype ι] in
theorem connected_part (i : ι) (x z : ∀ i, X i)
    (he : part f i (x i) = part f i (z i)) :
    Relation.EqvGen (edges (fun x => x i) f) x z :=
  lift_path f i ((part_iff _ _ _ _).mp he) x z rfl rfl

#print axioms atTime
end DelayedInformation.Blocks

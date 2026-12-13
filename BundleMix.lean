import BundleAdd

/-! Rounding a two-point time share preserves the upper rate. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

section
variable {p q : Point} {α β : ℝ} {n m : ℕ}
def offset (p q : Point) := |p.1-q.1| + |(p.1-p.2)-(q.1-q.2)|

theorem share_bound (l : q.1 ≤ p.1) (sum : α+β=1)
    (lo : (n:ℝ) ≤ (n+m:ℕ)*α) (hi : (n+m:ℕ)*α ≤ (n:ℝ)+1) :
    let z := α • p + β • q
    n*p.1+m*q.1 ≤ (n+m:ℕ)*z.1 ∧
    ((n+m:ℕ)*z.1 - (n*p.1+m*q.1)) +
       |n*(p.1-p.2)+m*(q.1-q.2)-(n+m:ℕ)*(z.1-z.2)| ≤ offset p q := by
  intro z
  let t := (↑(n+m):ℝ)*α - n
  have ht : 0 ≤ t := sub_nonneg.mpr lo
  have u : t ≤ 1 := by unfold t; linarith
  have eq : (n+m:ℕ)*z.1 - (n*p.1+m*q.1) = t*(p.1-q.1) := by
    change (n+m:ℕ)*(α*p.1+β*q.1) - _ = _
    unfold t
    rw [Nat.cast_add,show β = 1-α by linarith]
    ring
  have e : n*(p.1-p.2)+m*(q.1-q.2)-(n+m:ℕ)*(z.1-z.2) =
      -(t*((p.1-p.2)-(q.1-q.2))) := by
    change _ - (n+m:ℕ)*((α*p.1+β*q.1)-(α*p.2+β*q.2)) = _
    unfold t
    rw [Nat.cast_add,show β = 1-α by linarith]
    ring
  constructor
  · exact sub_nonneg.mp (eq.symm ▸ mul_nonneg ht (sub_nonneg.mpr l))
  rw [eq,e,abs_neg,abs_mul,abs_of_nonneg ht,offset,abs_of_nonneg (sub_nonneg.mpr l)]
  exact add_le_add (mul_le_of_le_one_left (sub_nonneg.mpr l) u)
    (mul_le_of_le_one_left (abs_nonneg _) u)
end

variable {J Y : Type} [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
    {W E : J → Type} [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
    (Q : ∀ j, Source (W j)) (a : ∀ j, W j → E j) (b : (∀ j, W j) → Y)

omit [Fintype Y] [∀ j, DecidableEq (W j)] in
theorem share_indices {p q : Point} (hp : p ∈ bundled Q a b) (hq : q ∈ bundled Q a b)
    (order : q.1 ≤ p.1) {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (sum : α+β=1) :
    α • p + β • q ∈ bundled Q a b := by
  obtain ⟨s,l,C,hC,cp⟩ := hp
  obtain ⟨r,d,D,hD,cq⟩ := hq
  have off : 0 ≤ offset p q := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨?_,?_,C+D+offset p q,add_nonneg (add_nonneg hC hD) off,?_⟩
  · change α*p.1+β*q.1 ≤ _
    exact (add_le_add (mul_le_mul_of_nonneg_left s ha)
      (mul_le_mul_of_nonneg_left r hb)).trans_eq (by rw [← add_mul,sum,one_mul])
  · exact add_le_add (mul_le_mul_of_nonneg_left l ha) (mul_le_mul_of_nonneg_left d hb)
  intro N
  have enough (n m : ℕ) (lo : (n:ℝ) ≤ (n+m:ℕ)*α) (hi : (n+m:ℕ)*α ≤ (n:ℝ)+1) :
      Nonempty (Bundle Q a b (n+m) (α • p + β • q)
        ((√(↑(n+m):ℝ)+1)*(C+D+offset p q))) := by
    obtain ⟨fit,e⟩ := share_bound order sum lo hi
    obtain ⟨v⟩ := bundle_add Q a b (cp n).some (cq m).some _ fit
    refine ⟨{ v with score := v.score.trans ?_ }⟩
    have i := sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_add_right n m))
    have j := sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_add_left m n))
    linarith only [e,mul_le_mul_of_nonneg_right i hC,mul_le_mul_of_nonneg_right j hD,
      mul_nonneg (sqrt_nonneg (↑(n+m):ℝ)) off]
  let n := ⌊(N:ℝ)*α⌋₊
  have u : (n:ℝ) ≤ N*α := Nat.floor_le (by positivity)
  have l : n ≤ N := Nat.cast_le (α:=ℝ) |>.mp (u.trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)))
  have h := enough n (N-n)
  rw [Nat.add_sub_of_le l] at h
  exact h u (Nat.lt_floor_add_one _).le

omit [Fintype Y] [∀ j, DecidableEq (W j)] in
theorem bundled_convex : Convex ℝ (bundled Q a b) := by
  intro p hp q hq α β ha hb e
  rcases le_total q.1 p.1 with l|l
  · exact share_indices Q a b hp hq l ha hb e
  rw [add_comm]
  exact share_indices Q a b hq hp l hb ha ((add_comm _ _).trans e)

theorem component_bundled : componentSet Q a b ⊆ bundled Q a b := by
  classical
  apply convexHull_min _ (bundled_convex Q a b)
  rintro _ ⟨U,_,K,hk,bl,rfl⟩
  exact bundle_product Q a b K hk bl

#print axioms component_bundled
end DelayedInformation.Blocks

import ScoreProduct

/-! For a product point obtain deterministic indices, with an error
uniform in the number of samples, including empty subblocks. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {J Y : Type} [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
    {W E : J → Type} [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
    (Q : ∀ j, Source (W j)) (a : ∀ j, W j → E j) (b : (∀ j, W j) → Y)

structure Bundle (n : ℕ) (p : Point) (err : ℝ) where
  r : J → ℝ
  lo : ∀ i, 0 ≤ r i
  hi : ∀ i, r i ≤ n * H (Q i) (a i)
  fit : ∑ i, r i ≤ n*p.1
  idx : ∀ i, Block n (W i) → Reg (r i)
  read : observes (access a) idx
  score : n*p.1 - H (independent (blocks Q n)) (collect idx) +
    mismatch (independent (blocks Q n)) (observe n b) (collect idx)
      (n*(p.1-p.2)) ≤ err

def bundled : Set Point := {p | p.1 ≤ componentH Q a ∧ p.2 ≤ p.1 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, Nonempty (Bundle Q a b n p ((√(n:ℝ)+1)*C))}

variable {U : J → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    (K : Family W U)

set_option maxHeartbeats 700000 in
theorem bundle_product (hk : legal K) (bl : blind (access a) K) :
    pt (independent Q) b (together K) ∈ bundled Q a b := by
  let c := fun i => 5*log 2 + spread (Q i) (K i)
  let d := remSpread (independent Q) (together K) b
  have pos (i) : 0 ≤ c i := by have := log2_pos; unfold c spread; positivity
  have nn : 0 ≤ d := sqrt_nonneg _
  have rateBound (i) : rate (Q i) (K i) ≤ H (Q i) (a i) :=
    (admissible_rate (Q i) (a i) (a i) (K i) (hk i) (bl i)).1
  have h : rate (independent Q) (together K) ≤ componentH Q a := by
    rw [rate_product Q K hk]
    exact sum_le_sum fun i _ => rateBound i
  have pc : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => pos i
  refine ⟨h,(dataProcessing _ _ _ (joint_kernel K hk)).1,3*(∑ i, c i)+d+2,
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) pc) nn) (by norm_num),fun n => ?_⟩
  let L := fun i => repeatK (K i) n
  have l : legal L := fun i => repeat_stoch _ _ (hk i)
  have rates (i) : rate (blocks Q n i) (L i) = n * rate (Q i) (K i) :=
    repeat_rate _ _ _ (hk i)
  obtain ⟨m,read,e⟩ := product_index (blocks Q n) (observe n b) L l
  refine ⟨fun i => rate (blocks Q n i) (L i),?_,?_,?_,m,?_,?_⟩
  · intro i
    obtain ⟨_,_,_,_,_,_,u⟩ := lemma2 _ _ (l i)
    exact u.nonneg
  · intro i
    exact (rates i).le.trans (mul_le_mul_of_nonneg_left (rateBound i) (Nat.cast_nonneg _))
  · change _ ≤ _ * rate (independent Q) (together K)
    rw [rate_product Q K hk,mul_sum]
    exact le_of_eq (sum_congr rfl fun i _ => rates i)
  · intro i z w eq
    apply read
    funext u
    unfold L repeatK together
    exact prod_congr rfl fun j _ => congrFun (bl i _ _ (eq j)) (u j)
  · have a : ∑ i, allowance (spread (blocks Q n i) (L i)) ≤
        (√(n:ℝ)+1)*(∑ i, c i) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      apply (min_le_left _ _).trans
      have u : spread (blocks Q n i) (L i) = √(n:ℝ)*spread (Q i) (K i) :=
        repeat_spread _ _ _ (hk i)
      rw [u]
      unfold c
      have s : 0 ≤ spread (Q i) (K i) := sqrt_nonneg _
      nlinarith only [s,mul_nonneg (sqrt_nonneg (n:ℝ)) log2_pos.le]
    unfold L at e a
    rw [rate_scale Q K hk,value_scale Q b K hk,rem_scale Q b K hk,← mul_sub] at e
    apply e.trans
    unfold d at *
    linarith only [a,nn,sqrt_nonneg (n:ℝ)]

#print axioms bundle_product
end DelayedInformation.Blocks

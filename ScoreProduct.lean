import IndexScore

/-! One deterministic product tuple controls both deviations. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
variable {X U : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
variable (P : ∀ i, Source (X i)) (y : (∀ i, X i) → Y) (K : Family X U)


theorem product_index (hk : legal K) :
    ∃ m : ∀ j, X j → Reg (rate (P j) (K j)),
      (∀ j x z, K j x = K j z → m j x = m j z) ∧
      rate (independent P) (together K) - H (independent P) (collect m) +
        mismatch (independent P) y (collect m)
          (rate (independent P) (together K) - value (independent P) y (together K)) ≤
      3*(∑ j, allowance (spread (P j) (K j))) + remSpread (independent P) (together K) y + 2 := by
  choose D fin de W f i h using fun j => lemma2 (P j) (K j) (hk j)
  let R := independent W
  let g := fun (x : ∀ j, X j) => collect (fun j => f j (x j))
  have law (x : ∀ j, X j) : mass R (g x) = together K x := by
    funext v
    rw [drawn_mass W f x v]
    exact prod_congr rfl fun j _ => congrFun ((h j).law (x j)) (v j)
  let M := fun j => stored (P j) (K j) (f j) (i j)
  let L := fun j => discarded (f j) (i j) (register (P j) (K j))
  let m := fun z : (∀ j, X j) × (∀ j, D j) => fun j => M j (z.1 j,z.2 j)
  let a := fun z : (∀ j, X j) × (∀ j, D j) => fun j => L j (z.1 j,z.2 j)
  have dec (x z) (u : m x = m z) (v : a x = a z) (b : x.2 = z.2) :
      simulated g x = simulated g z := by
    funext j
    exact decode_rank (f j) (i j) (h j).injective (B := register (P j) (K j)) (states_pos _)
      (x.1 j,x.2 j) (z.1 j,z.2 j) (congrFun u j) (congrFun v j) (congrFun b j)
  have bd : H (cross (independent P) R) a ≤ ∑ j, allowance (spread (P j) (K j)) :=
    (cross_collect P W L).le.trans (sum_le_sum fun j _ => (h j).discardedEntropy)
  obtain ⟨d,e⟩ := select_index (independent P) y R m (together K) g a law dec
  refine ⟨fun j x => M j (x,d j),?_,e.trans (by gcongr)⟩
  intro j x z l
  simp only [M,stored,kept,simulated,(h j).localRows x z l]

omit [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (U i)] in
theorem rate_scale (hk : legal K) (n : ℕ) :
    rate (independent (blocks P n)) (together (fun i => repeatK (K i) n)) =
      n * rate (independent P) (together K) := by
  rw [rate_product _ _ (fun i => repeat_stoch _ _ (hk i)),rate_product P K hk,mul_sum]
  exact sum_congr rfl fun i _ => repeat_rate (P i) (K i) n (hk i)

theorem rem_scale (hk : legal K) (n : ℕ) :
    remSpread (independent (blocks P n)) (together (fun i => repeatK (K i) n)) (observe n y) =
      √(n:ℝ) * remSpread (independent P) (together K) y := by
  rw [← repeat_remSpread _ _ _ n (joint_kernel K hk)]
  let R := iid (independent P) n
  let W := independent (blocks P n)
  let L := together (fun i => repeatK (K i) n)
  let D := repeatK (together K) n
  have hm (v) : mass W (observe n y) v = mass R (repeatMap y n) v := by
    unfold mass cell
    rw [sum_filter,sum_filter]
    simpa only [mul_ite,mul_one,mul_zero] using reindex P n
      (fun z => if observe n y z = v then 1 else 0)
  have hj (v u) : DelayedInformation.joint W (observe n y) L v u =
      DelayedInformation.joint R (repeatMap y n) D v (transposeX n U u) := by
    unfold DelayedInformation.joint cell L
    rw [sum_filter,sum_filter]
    have h := reindex P n (fun z => if observe n y z = v then
      together (fun i => repeatK (K i) n) z u else 0)
    simp only [transpose_kernel,Equiv.apply_symm_apply] at h
    simp only [transpose_kernel]
    simpa only [mul_ite,mul_zero] using h
  unfold remSpread
  rw [rate_scale P K hk,value_scale P y K hk,repeat_rate _ _ _ (joint_kernel K hk),
    repeat_value _ _ _ (joint_kernel K hk)]
  apply congrArg Real.sqrt
  rw [reindex]
  apply sum_congr rfl
  intro v _
  apply congrArg ((R.p v) * ·)
  apply Fintype.sum_equiv (transposeX n U)
  intro u
  unfold W at hm hj
  unfold L at hj
  simp only [remDensity,hm,hj,transpose_kernel,Equiv.apply_symm_apply]
  rfl

#print axioms rem_scale
end DelayedInformation.Blocks

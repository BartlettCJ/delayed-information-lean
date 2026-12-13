import IndexLemma
import FixDesign

/-! A simultaneous deterministic code for every product kernel. The
input alphabets may themselves be entire blocks. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
variable {X U : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
variable (P : ∀ i, Source (X i)) (y : (∀ i, X i) → Y) (K : Family X U)

theorem local_code (hk : legal K) :
    ∃ m : ∀ j, X j → Fin (register (P j) (K j)),
      (∀ j x z, K j x = K j z → m j x = m j z) ∧
      value (independent P) y (together K) - ∑ j, allowance (spread (P j) (K j)) ≤
        H (independent P) y - cond (independent P) y (collect m) := by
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
  obtain ⟨d,e⟩ := fix_decoded (independent P) R y m (together K) g a law dec
  refine ⟨fun j x => M j (x,d j),?_,(sub_le_sub_left bd _).trans e⟩
  intro j x z l
  simp only [M,stored,kept,simulated,(h j).localRows x z l]

omit [DecidableEq ι] in
theorem simultaneous_fit (hk : legal K) {r : ℝ} (hr : ∑ j, rate (P j) (K j) ≤ r) :
    ∏ j, register (P j) (K j) ≤ states r := by
  unfold register states
  rw [prod_pow_eq_pow_sum]
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.le_floor
  rw [Nat.cast_sum]
  apply le_trans _ (div_le_div_of_nonneg_right hr log2_pos.le)
  rw [DelayedInformation.sum_div]
  apply sum_le_sum
  intro j _
  obtain ⟨_,_,_,_,_,_,h⟩ := lemma2 (P j) (K j) (hk j)
  exact Nat.floor_le (div_nonneg h.nonneg log2_pos.le)

#print axioms local_code
#print axioms simultaneous_fit
end DelayedInformation.Blocks

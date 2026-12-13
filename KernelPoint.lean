import ChannelBlock
import Operational

/-! A separate encoder at every product point, uniformly in block length. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
variable {X U : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
variable (P : ∀ i, Source (X i)) (y : (∀ i, X i) → Y) (K : Family X U)

omit [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    [Fintype Y] [DecidableEq Y] in
theorem transpose_kernel (n : ℕ) (z : ArrayX n X) (u : ArrayX n U) :
    together (fun i => repeatK (K i) n) z u =
    repeatK (together K) n (transposeX n X z) (transposeX n U u) := by
  unfold repeatK together
  exact prod_comm

omit [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (X i)] in
theorem transpose_value (n : ℕ) :
    value (independent (blocks P n)) (observe n y) (together (fun i => repeatK (K i) n)) =
    value (iid (independent P) n) (repeatMap y n) (repeatK (together K) n) := by
  rw [value,value,output_entropy,repeat_entropy]
  congr 1
  unfold residual
  apply congrArg₂ (· - ·)
  · apply sum_congr rfl
    intro v _
    apply Fintype.sum_equiv (transposeX n U)
    intro u
    congr 1
    unfold DelayedInformation.joint cell
    rw [sum_filter,sum_filter]
    have h := reindex P n (fun z => if observe n y z = v then
      together (fun i => repeatK (K i) n) z u else 0)
    simp only [transpose_kernel,Equiv.apply_symm_apply] at h
    simp only [transpose_kernel]
    simpa only [mul_ite,mul_zero] using h
  · apply Fintype.sum_equiv (transposeX n U)
    intro u
    congr 1
    unfold out
    rw [reindex]
    simp only [transpose_kernel,Equiv.apply_symm_apply,iid]

theorem value_scale (hk : legal K) (n : ℕ) :
    value (independent (blocks P n)) (observe n y) (together (fun i => repeatK (K i) n)) =
      n * value (independent P) y (together K) := by
  rw [transpose_value,repeat_value _ _ _ (joint_kernel K hk)]

def Achieves (p : Point) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    n * p.2 - C*√(n:ℝ) ≤ V P y n (states (n*p.1))

theorem code_point (hk : legal K) :
    Achieves P y (∑ i, rate (P i) (K i),value (independent P) y (together K)) := by
  let c := fun i => 5*log 2 + spread (P i) (K i)
  have pos (i) : 0 ≤ c i := by have := log2_pos; unfold c spread; positivity
  refine ⟨∑ i, c i,sum_nonneg (fun i _ => pos i),fun n hn => ?_⟩
  let L := fun i => repeatK (K i) n
  have hl : legal L := fun i => repeat_stoch _ _ (hk i)
  have w : ∑ i, rate (blocks P n i) (L i) = n * ∑ i, rate (P i) (K i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => repeat_rate (P i) (K i) n (hk i)
  let d : Allocation ι (states (n * ∑ i, rate (P i) (K i))) :=
    ⟨fun i => register (blocks P n i) (L i),fun _ => states_pos _,
      simultaneous_fit (blocks P n) L hl w.le⟩
  obtain ⟨m,_,e⟩ := local_code (blocks P n) (observe n y) L hl
  have b : ∑ i, allowance (spread (blocks P n i) (L i)) ≤ (∑ i, c i)*√(n:ℝ) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    apply (min_le_left _ _).trans
    have a : spread (blocks P n i) (L i) = √(n:ℝ) * spread (P i) (K i) :=
      repeat_spread (P i) (K i) n (hk i)
    rw [a]
    unfold c
    linarith only [mul_le_mul_of_nonneg_left
      (one_le_sqrt.mpr (show (1:ℝ) ≤ n by exact_mod_cast hn)) log2_pos.le]
  have h := e.trans (feasible_le _ _ d m)
  unfold L at h
  rw [value_scale P y K hk n] at h
  exact (sub_le_sub_left b _).trans h

#print axioms code_point
end DelayedInformation.Blocks

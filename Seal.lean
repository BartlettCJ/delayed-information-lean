import IndexScore

/-! Once the terminal fibres are fixed, one scalar error controls both
relevance and every residual cut of the joint recoding. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {W E F A M : Type} [Fintype W] [Fintype A] [DecidableEq A]
  [Fintype M] [DecidableEq M] [Fintype F] [DecidableEq F]
  {r s k ε δ C : ℝ} (P : Source W) (x : W → E) (y : W → F)
  (G : Gate W) (R : Source A) (f : A → Front x r s) (m : W → M)

theorem finish_front (gate : ∀ a v, r ≤ v → v ≤ s → G _ ((f a).live v))
    (live : ∀ v, r ≤ v → v ≤ s → v-(r-H P m + δ) ≤ avg R (fun a => H P ((f a).live v)))
    (last : ∀ a u v, (f a).live r u = (f a).live r v ↔ m u = m v)
    (cap : H P m ≤ r) (err : r-H P m + mismatch P y m k ≤ ε)
    (l : ε+δ ≤ C) (q : ε+2*log 2 ≤ C) :
    gateCodes P x y G r s k C C C := by
  have pos : 0 ≤ mismatch P y m k := avg_nn _ fun _ => abs_nonneg _
  obtain ⟨relevance,tail⟩ := mismatch_bounds P y m k
  apply extend_codes x P y G R f gate
  · intro v a b
    exact le_trans (by linarith only [pos,err,l]) (live v a b)
  · apply le_trans _ (avg_le R (f := fun _ => H P m - cond P m y) ?_)
    · rw [avg_const]
      linarith only [err,relevance,q,log2_pos]
    intro a
    rw [sameH P _ _ (last a),recode_cond P y _ _ (last a)]
  have point (z : W × A) : ci (cross P R) (lastIndex x f) (firstY y &ₘ Prod.snd) z =
      ci P m y z.1 := by
    rw [with_seed_info,ci_eq,ci_eq]
    congr 1
    apply surprise_same
    simp [pair,lastIndex,firstY,last]
  have e : plus (cross P R) (fun z => k-ci (cross P R) (lastIndex x f) (firstY y &ₘ Prod.snd) z) =
      plus P (fun z => k-ci P m y z) := by
    simp only [plus,point]
    rw [avg_cross]
    simp only [← sum_mul,R.total,one_mul,avg]
  rw [e]
  linarith only [cap,tail,err,q]

#print axioms finish_front
end DelayedInformation.Blocks

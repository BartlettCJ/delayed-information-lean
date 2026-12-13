import Expired
import Ledger

/-! The live discard and the paid portion of the pooled balance. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ω X Y : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
variable (P : ∀ i, Source (Ω i)) (x : ∀ i, Ω i → X i) (y : ∀ i, Ω i → Y i)
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
variable (g : (∀ i, Ω i) → A) (f : (∀ i, Ω i) → D)
variable {T : ℕ} (τ : Clock ι T)
namespace Clock

variable {Z : ℕ → Type} [∀ t, Fintype (Z t)] [∀ t, DecidableEq (Z t)]
  (S : ∀ t, (∀ i, Ω i) → Z t) {B : ℕ → ℝ}

variable (run : legalBank (τ.input x) (τ.output y) S T B)

def admitted (t : ℕ) := τ.incoming P (complete Ω) S t - τ.incoming P y S t

theorem paid_eq (t : ℕ) :
    τ.discarded P x S y t = τ.discarded P x S (complete Ω) t +
      Ledger.cleared (τ.admitted P y S) (τ.stock P y S) t := by
  simp only [discarded,Ledger.cleared,admitted,incoming_eq,stock]
  ring

include run in
theorem paid_nonneg (t : ℕ) (ht : t < T) :
    0 ≤ Ledger.cleared (τ.admitted P y S) (τ.stock P y S) t := by
  have p := τ.paid_eq P x y S t
  rw [← sub_eq_iff_eq_add',τ.discarded_eq P x y S run y t ht (fun _ _ _ => id),
    τ.discarded_eq P x y S run (complete Ω) t ht (fun i _ _ e => congrArg (y i) e)] at p
  rw [← p]
  apply sub_nonneg.mpr
  apply cond_refine
  simp only [pair,Prod.mk.injEq,panel_eq,complete,id_eq]
  exact fun _ _ h => ⟨h.1,fun i a => congrArg (y i) (h.2 i a)⟩

omit [∀ i, DecidableEq (Ω i)] in
include run in
theorem discarded_le (t : ℕ) (ht : t < T) :
    τ.discarded P x S y t ≤
      eventLoss (independent P) (S t) (S (t+1)) (τ.input x t) (τ.output y t) := by
  rw [τ.discarded_eq P x y S run y t ht (fun _ _ _ => id)]
  apply cond_refine
  intro u v e
  simp only [pair,Prod.mk.injEq,panel_eq] at e ⊢
  refine ⟨e.1,?_⟩
  funext i
  simp only [output,collect,mask]
  split
  · exact congrArg some (e.2 i (by rw [past_iff]; omega))
  rfl

include run in
theorem reset_bound (t : ℕ) (ht : t < T) :
    τ.discarded P x S (complete Ω) t +
      Ledger.cleared (τ.admitted P y S) (τ.stock P y S) t ≤
      eventLoss (independent P) (S t) (S (t+1)) (τ.input x t) (τ.output y t) :=
  (τ.paid_eq P x y S t).symm.le.trans (τ.discarded_le P x y S run t ht)

#print axioms paid_nonneg
#print axioms reset_bound
end Clock
end DelayedInformation.Blocks

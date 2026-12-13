import Ambient
import Storage

/-! The observation date of each job supplies a single-letter channel
of exactly the final live rate. The block message includes earlier jobs. -/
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

def exposePast (i : ι) := g &ₘ panel (complete Ω) (prior i)

omit [∀ i, DecidableEq (Ω i)] in
theorem job_marginal (i : ι) : H (independent P) ((y i) ∘ (jobCoord P i).read) = H (P i) (y i) := by
  have e := factor_entropy (jobCoord P i) (fun _ => ()) (y i) (fun _ _ => rfl)
  rw [entropy_const,add_zero] at e
  exact (sameH _ _ _ (by simp [finer,pair])).trans e

theorem live_info (i : ι) : delta P (complete Ω) g i =
    H (independent P) (exposePast g i) -
    cond (independent P) (exposePast g i) (jobCoord P i).read := by
  rw [delta_info,← job_marginal P (complete Ω) i,mutual_symm]
  rfl

theorem output_info (i : ι) : delta P y g i ≤ H (independent P) (exposePast g i) -
    cond (independent P) (exposePast g i) ((y i) ∘ (jobCoord P i).read) := by
  rw [delta_info,← job_marginal P y i,mutual_symm _ (exposePast g i)]
  apply sub_le_sub_left
  apply cond_refine
  simp only [exposePast,pair,Prod.mk.injEq,panel_eq,complete,id_eq]
  exact fun _ _ h => ⟨h.1,fun j e => congrArg (y j) (h.2 j e)⟩

variable {T : ℕ} (τ : Clock ι T)

variable (n : ι → ℕ)

def sampleLaws := fun i => iid (P i) (n i)
def copies := fun i => repeatMap (x i) (n i)

variable {Z : ℕ → Type} [∀ t, Fintype (Z t)] [∀ t, DecidableEq (Z t)]
  (S : ∀ t, (∀ i, Block (n i) (Ω i)) → Z t) {B : ℕ → ℝ}
variable (run : legalBank (τ.input (copies x n)) (τ.output (copies y n)) S T B)

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
include run in
theorem extract_channel (i : ι) :
    ∃ p ∈ channels (P i) (x i) (y i),
      n i * p.1 = τ.live (sampleLaws P n) S i (τ.d i) ∧
      delta (sampleLaws P n) (copies y n) (S (τ.d i)) i ≤ n i*p.2 := by
  let C : Coordinate (independent (sampleLaws P n)) (iid (P i) (n i)) :=
    jobCoord (sampleLaws P n) i
  have pp (u v w) : C.put (C.put u v) w = C.put u w := Function.update_idem _ _ _
  let g := exposePast (S (τ.d i)) i
  have read (u v w) (e : repeatMap (x i) (n i) v = repeatMap (x i) (n i) w) :
      g (C.put u v) = g (C.put u w) := by
    apply Prod.ext
    · exact τ.pre_visible _ _ S run i u v w e
    rw [show (g (C.put u v)).2 = panel (complete _) (prior i) (C.put u v) from rfl,
      show (g (C.put u w)).2 = panel (complete _) (prior i) (C.put u w) from rfl,panel_eq]
    intro j hj
    have l : j ≠ i := (mem_filter.mp hj).2.ne
    simp [complete,C,jobCoord,l]
  obtain ⟨p,hp,a,b⟩ := block_channel C pp (x i) (y i) g read
  refine ⟨p,hp,?_,(output_info _ _ _ i).trans b⟩
  rw [Clock.live,if_pos le_rfl,live_info]
  exact a

#print axioms extract_channel
end DelayedInformation.Blocks

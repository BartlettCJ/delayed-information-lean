import Coding

/-! Joint minus separate relevance, in the two orientations of the
same iid array. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type} [∀ i, Fintype (X i)]
variable [Fintype Y] [DecidableEq Y]
variable (P : ∀ i, Source (X i)) (f : (∀ i, X i) → Y)

def J (n B : ℕ) := joint (iid (independent P) n) (repeatMap f n) B
def V (n B : ℕ) := relevance (blocks P n) (observe n f) B
def saving (r : ℝ) (n : ℕ) := J P f n (states (n*r)) - V P f n (states (n*r))

omit [Fintype Y] [DecidableEq Y] in
theorem same_output {D : Type} [Fintype D] [DecidableEq D] (n : ℕ)
    (g : Block n Y → D) :
    H (independent (blocks P n)) (g ∘ observe n f) =
      H (iid (independent P) n) (g ∘ repeatMap f n) := by
  unfold H
  apply sum_congr rfl
  intro y _
  congr 1
  have h := reindex P n (fun x => if (g ∘ observe n f) x = y then (1:ℝ) else 0)
  simpa only [mass,cell,sum_filter,mul_ite,mul_one,mul_zero] using h

theorem separate_le_joint (n B : ℕ) (hb : 1 ≤ B) : V P f n B ≤ J P f n B := by
  apply csSup_le (gains_ne (blocks P n) (observe n f) hb)
  rintro _ ⟨d,m,rfl⟩
  obtain ⟨g,hg⟩ := deterministic_label (independent (blocks P n)) (observe n f) (collect m)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ∀ i, Msg d i) (β := Fin B)
    (by simp only [Fintype.card_pi,Msg,Fintype.card_fin]; exact d.fits)
  have h := (coarsen (independent (blocks P n)) (g ∘ observe n f) ((e ∘ g) ∘ observe n f)
    (fun _ _ he => e.injective he)).1
  rw [same_output P f n (e ∘ g)] at h
  apply (hg.trans h).trans
  unfold J joint
  exact le_sub_comm.mp (loss_map (iid (independent P) n) (repeatMap f n) (e ∘ g))

theorem saving_nn (r : ℝ) (n : ℕ) : 0 ≤ saving P f r n :=
  sub_nonneg.mpr (separate_le_joint P f n _ (states_pos _))

theorem joint_ceiling (n B : ℕ) (hb : 1 ≤ B) :
    J P f n B ≤ log B ∧ J P f n B ≤ n * H (independent P) f := by
  have e := joint_cap (iid (independent P) n) (repeatMap f n) hb
  rw [repeat_entropy] at e
  exact e

#print axioms separate_le_joint
end DelayedInformation.Blocks

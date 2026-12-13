import Condition

/-! Derandomisation with the original message alphabet and no shared seed. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω A B D : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype D]
variable [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable (P : Source Ω) (a : Ω → A) (b : Ω → B)

/-- For each label choose the message that best predicts it under the
original code's posterior. The new message uses only the label. -/
theorem deterministic_label [Nonempty B] :
    ∃ g : A → B, H P a - cond P a b ≤ H P (g ∘ a) := by
  have pick (u : A) : ∃ v, ∀ w, pred P a b w u ≤ pred P a b v u := by
    obtain ⟨v,_,hv⟩ := exists_max_image univ (fun v => pred P a b v u) univ_nonempty
    exact ⟨v,fun w => hv w (mem_univ w)⟩
  choose g hg using pick
  have le (x) := hg (a x) (b x)
  have t := score_bound P a (g ∘ a) (pred P a b) (pred_nn P a b) (pred_sum P a b)
    (fun x => (pred_pos P a b x).trans_le (le x))
  have e : H P (a &ₘ g ∘ a) = H P a :=
    sameH _ _ _ (by
      intro x z
      exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h (congrArg g h)⟩)
  have m : cond P a (g ∘ a) ≤ cond P a b := by
    rw [cond_expand P a b]
    exact t.trans (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
      (neg_le_neg (log_le_log (pred_pos P a b x) (le x))) (P.pos x).le))
  refine ⟨g,?_⟩
  unfold cond at m
  rw [e] at m
  exact sub_le_comm.mp m

def loss (B : Type) [Fintype B] [DecidableEq B] :=
  H P a - sSup (Set.range fun g : A → B => H P (g ∘ a))

theorem loss_attained (B : Type) [Fintype B] [DecidableEq B] [Nonempty B] :
    ∃ g : A → B, loss P a B = H P a - H P (g ∘ a) := by
  obtain ⟨g,_,hg⟩ := exists_max_image univ (fun g : A → B => H P (g ∘ a)) univ_nonempty
  have eq : IsGreatest (Set.range fun u : A → B => H P (u ∘ a)) (H P (g ∘ a)) := by
    refine ⟨⟨g,rfl⟩,?_⟩
    rintro _ ⟨h,rfl⟩
    exact hg h (mem_univ h)
  exact ⟨g,congrArg (fun w => H P a - w) eq.csSup_eq⟩

theorem loss_le [Nonempty B] : loss P a B ≤ cond P a b := by
  obtain ⟨g,hg⟩ := deterministic_label P a b
  have h : H P (g ∘ a) ≤ sSup (Set.range fun h : A → B => H P (h ∘ a)) :=
    le_csSup (Set.finite_range _).bddAbove ⟨g,rfl⟩
  unfold loss
  linarith

theorem loss_nn (B : Type) [Fintype B] [DecidableEq B] [Nonempty B] :
    0 ≤ loss P a B := by
  obtain ⟨g,e⟩ := loss_attained P a B
  rw [e]
  exact sub_nonneg.mpr (coarsen P _ a (fun _ _ h => congrArg g h)).1

theorem entropy_const (v : A) : H P (fun _ => v) = 0 := by
  rw [expand]
  simp [mass,cell,P.total]

theorem cond_const (v : B) : cond P a (fun _ => v) = H P a := by
  rw [cond, entropy_const, sub_zero]
  exact sameH _ _ _ (by simp [pair])

theorem cond_le : cond P a b ≤ H P a := by
  rw [← cond_const P a ()]
  exact cond_refine _ _ _ _ (fun _ _ _ => rfl)

theorem output_le (d : Ω → D) (h : ∀ x z, b x = b z → a x = a z) :
    cond P a d ≤ cond P b d := by
  unfold cond
  exact sub_le_sub ((coarsen P (a &ₘ d) (b &ₘ d)
    (fun x z e => Prod.ext (h x z (congrArg Prod.fst e)) (congrArg (Prod.snd : B × D → D) e))).1) le_rfl

theorem chain_le (d : Ω → D) :
    cond P (a &ₘ b) d ≤ cond P b d + cond P a d := by
  rw [chain]
  exact add_le_add le_rfl (cond_refine P a d _ (fun _ _ h => congrArg Prod.snd h))

#print axioms deterministic_label
#print axioms loss_le
end DelayedInformation.Blocks

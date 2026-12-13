import AggregationBridge

/-!
An entropy cover for arbitrary correlated selections. A single observation
can disclose many entries. Each entry only needs a marginal inclusion
probability. No independence among entries or among selections is required.
-/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω Z Y E I T : Type} [Fintype Ω] [Fintype Z] [Fintype Y] [Fintype E]
variable [Fintype T] [DecidableEq T] [DecidableEq Y] [DecidableEq E]
variable (P : Source Ω) (Q : Source Z) (t : Ω → T)
    (y : Z → Ω → Y) (entry : I → Ω → E)

omit [Fintype Z] [Fintype T] [DecidableEq T] in
theorem cond_reveal {B : Type} [Fintype B] [DecidableEq B] (b : Ω → B)
    (o : Ω → Y) (e : Ω → E) (h : ∀ x z, o x = o z → e x = e z) :
    cond P o b = cond P e b + cond P o (e &ₘ b) := by
  have he : H P ((o &ₘ e) &ₘ b) = H P (o &ₘ b) := by
    apply sameH
    simp only [pair,Prod.mk.injEq]
    exact fun x z => ⟨fun m => ⟨m.1.1,m.2⟩,fun m => ⟨⟨m.1,h x z m.1⟩,m.2⟩⟩
  rw [← chain]
  unfold cond
  rw [he]

/-- A fractional cover can recover a target up to information in the side
label. Requiring separation only within the side-label fibres allows induction. -/
theorem fractional (s : Finset I) (hit : Z → I → Prop) [∀ z, DecidablePred (hit z)]
    {γ : ℝ} (cover : ∀ i ∈ s, γ ≤ ∑ z, if hit z i then Q.p z else 0)
    (see : ∀ i ∈ s, ∀ z, hit z i → ∀ x w, y z x = y z w → entry i x = entry i w)
    {B : Type} [Fintype B] [DecidableEq B] (b : Ω → B)
    (decode : ∀ x w, b x = b w → (∀ i ∈ s, entry i x = entry i w) → t x = t w) :
    γ * cond P t b ≤ ∑ z, Q.p z * cond P (y z) b := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty =>
    rw [cond_of_function P t b (fun x w hb => decode x w hb (by simp)), mul_zero]
    exact sum_nonneg fun z _ => mul_nonneg (Q.pos z).le (cond_nn P _ b)
  | @insert i s hi ih =>
    let e := entry i
    have r := ih (fun j hj => cover j (mem_insert_of_mem hj))
      (fun j hj => see j (mem_insert_of_mem hj)) (e &ₘ b) (by
        intro x w hw hh
        apply decode x w (congrArg Prod.snd hw)
        intro j hj
        rcases mem_insert.mp hj with h|h
        · subst j
          exact congrArg Prod.fst hw
        · exact hh j h)
    have step (z : Z) :
        (if hit z i then Q.p z else 0) * cond P e b +
          Q.p z * cond P (y z) (e &ₘ b) ≤ Q.p z * cond P (y z) b := by
      by_cases hz : hit z i
      · rw [if_pos hz, ← mul_add]
        exact le_of_eq (congrArg (fun a => Q.p z * a)
          (cond_reveal P b (y z) e (see i (mem_insert_self _ _) z hz)).symm)
      · rw [if_neg hz, zero_mul, zero_add]
        exact mul_le_mul_of_nonneg_left
          (cond_refine P (y z) b _ (fun _ _ h => congrArg Prod.snd h)) (Q.pos z).le
    have all := sum_le_sum (s := univ) (fun z _ => step z)
    rw [sum_add_distrib,← sum_mul] at all
    by_cases g : 0 ≤ γ
    · have u : cond P t b ≤ cond P e b + cond P t (e &ₘ b) := by
        rw [← chain]
        exact output_le P _ _ _ (fun _ _ h => congrArg Prod.fst h)
      have v := mul_le_mul_of_nonneg_right (cover i (mem_insert_self _ _)) (cond_nn P e b)
      have a := mul_le_mul_of_nonneg_left u g
      rw [mul_add] at a
      exact a.trans ((add_le_add v r).trans all)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge g) (cond_nn P _ _)).trans
        (sum_nonneg fun z _ => mul_nonneg (Q.pos z).le (cond_nn P _ _))

#print axioms fractional
end DelayedInformation.Blocks

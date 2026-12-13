import Quotient

/-! Recovering the simulated auxiliary from the design, the retained
residue and the discarded quotient. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω Y M J D U X : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
    [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]
    [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U]

theorem swap_cond (P : Source Ω) (m : Ω → M) (y : Ω → Y) (w : Ω → D) :
    cond P y w - cond P y (m &ₘ w) = cond P m w - cond P m (y &ₘ w) := by
  have e : cond P (m &ₘ y) w = cond P (y &ₘ m) w := by
    rw [cond,cond]
    congr 1
    apply sameH
    simp [pair,and_comm]
  rw [chain,chain] at e
  linarith only [e]

theorem decode_cond (P : Source Ω) (y : Ω → Y) (m : Ω → M)
    (j : Ω → J) (w : Ω → D) (u : Ω → U)
    (decode : ∀ x z, m x = m z → j x = j z → w x = w z → u x = u z) :
    cond P y (m &ₘ w) ≤ cond P y u + H P j := by
  have a := output_le P y (y &ₘ j) (m &ₘ w) (fun _ _ h => congrArg Prod.fst h)
  rw [chain,add_comm] at a
  apply a.trans
  apply add_le_add _ (cond_le _ _ _)
  apply cond_refine
  intro x z e
  simp only [pair,Prod.mk.injEq] at e
  exact decode _ _ e.2.1 e.1 e.2.2

variable [Fintype X] (P : Source X) (W : Source D) (K : X → U → ℝ) (f : X → D → U)
    (i : D → U → Fin (Fintype.card U))

def kept (B : ℕ) (h : 0 < B) (z : X × D) : Fin B :=
  ⟨(i z.2 (simulated f z)).val % B,Nat.mod_lt _ h⟩

omit [Fintype X] [DecidableEq U] [Fintype D] [DecidableEq D] in
theorem decode_rank (inj : ∀ d, Function.Injective (i d)) {B} (hb : 0 < B)
    (x z : X × D) (m : kept f i B hb x = kept f i B hb z)
    (j : discarded f i B x = discarded f i B z) (w : x.2 = z.2) :
    simulated f x = simulated f z := by
  apply inj x.2
  apply Fin.ext
  let a := (i x.2 (simulated f x)).val
  let b := (i x.2 (simulated f z)).val
  have u := congrArg Fin.val m
  have v := congrArg Fin.val j
  simp only [kept,discarded,quotient,← w] at u v
  change a % B = b % B at u
  change a / B = b / B at v
  exact (Nat.mod_add_div a B).symm.trans (by rw [u,v,Nat.mod_add_div])

theorem relevance_bound (law : ∀ x, mass W (f x) = K x)
    (inj : ∀ d, Function.Injective (i d)) {B} (hb : 0 < B) (y : X → Y) :
    value P y K ≤
      cond (cross P W) (kept f i B hb) Prod.snd -
      cond (cross P W) (kept f i B hb) (firstY y &ₘ Prod.snd) +
      H (cross P W) (discarded f i B) := by
  have a := decode_cond (cross P W) (firstY y) (kept f i B hb)
    (discarded f i B) Prod.snd (simulated f) (decode_rank f i inj hb)
  rw [simulated_cond P W K f law] at a
  rw [← swap_cond,design_free,value]
  linarith only [a]

variable [DecidableEq X]

omit [DecidableEq D] in
theorem rate_nonneg (hk : Stoch K) (law : ∀ x, mass W (f x) = K x) : 0 ≤ rate P K := by
  have a := cond_le (cross P W) (firstY (D:=D) (id : X → X)) (simulated f)
  rw [simulated_cond P W K f law] at a
  have e : H (cross P W) (firstY (D:=D) (id : X → X)) = H P id := by
    have h := factor_entropy (leftDraw P W) (fun _ => ()) id (fun _ _ => rfl)
    have b := cond_const (cross P W) (firstY (D:=D) (id : X → X)) ()
    rw [cond] at b
    change H (cross P W) (firstY id &ₘ fun _ => ()) = _ at h
    linarith only [h,b]
  rw [e] at a
  rw [← id_value P K hk,value]
  exact sub_nonneg.mpr a

#print axioms relevance_bound
end DelayedInformation.Blocks

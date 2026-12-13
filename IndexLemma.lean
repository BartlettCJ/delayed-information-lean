import IndexBounds
import Simulation

/-! Lemma 2, in natural units. X can be the complete supported
world including any observation noise. Equal rows of the stochastic kernel
always give identical encodings at each fixed design. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {X U D : Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
    [Fintype D] [DecidableEq D]
variable (P : Source X) (K : X → U → ℝ) (W : Source D)
    (f : X → D → U) (i : D → U → Fin (Fintype.card U))

def register := states (rate P K)
def stored := kept f i (register P K) (states_pos _)

structure IndexResult (P : Source X) (K : X → U → ℝ) (W : Source D)
    (f : X → D → U) (i : D → U → Fin (Fintype.card U)) : Prop where
  law : ∀ x, mass W (f x) = K x
  localRows : ∀ x z, K x = K z → f x = f z
  injective : ∀ d, Function.Injective (i d)
  nonneg : 0 ≤ rate P K
  discardedEntropy : H (cross P W) (discarded f i (register P K)) ≤ allowance (spread P K)
  live : rate P K - allowance (spread P K) ≤ cond (cross P W) (stored P K f i) Prod.snd
  residual : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (y : X → Y),
    cond (cross P W) (stored P K f i) (firstY y &ₘ Prod.snd) ≤
      rate P K - value P y K + allowance (spread P K)

theorem lemma2 (hk : Stoch K) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (W : Source D)
      (f : X → D → U) (i : D → U → Fin (Fintype.card U)), IndexResult P K W f i := by
  classical
  letI : Nonempty X := by
    by_contra h
    letI : IsEmpty X := not_nonempty_iff.mp h
    have e := P.total
    simp at e
  have nn (u : U) : 0 ≤ out P K u :=
    sum_nonneg fun x _ => mul_nonneg (P.pos x).le ((hk x).1 u)
  obtain ⟨D,inst,W,⟨a⟩⟩ := Clocks.simulate K hk (out P K) nn (out_norm P K hk) (out_pos P K hk)
  let c := fun x => Function.invFun K (K x)
  have eq (x : X) : K (c x) = K x := Function.invFun_eq ⟨x,rfl⟩
  let g := fun x => a.pick (c x)
  have law (x) : mass W (g x) = K x := (a.law _).trans (eq x)
  have loc (x z) (e : K x = K z) : g x = g z := by simp only [g,c,e]
  have r := rate_nonneg P W K g hk law
  have h : H (cross P W) (discarded g a.index (register P K)) ≤ allowance (spread P K) := by
    apply discarded_bound P K W g a.index hk r law
    intro x u p
    have b := a.rank (c x) u (by rw [eq]; exact p)
    rw [eq] at b
    exact b
  let m := stored P K g a.index
  have hb : 0 < register P K := states_pos _
  have v {Y : Type} [Fintype Y] [DecidableEq Y] (y : X → Y) :
      value P y K ≤ cond (cross P W) m Prod.snd -
        cond (cross P W) m (firstY y &ₘ Prod.snd) + allowance (spread P K) :=
    (relevance_bound P W K g a.index law a.injective hb y).trans (add_le_add le_rfl h)
  refine ⟨D,inst,inferInstance,W,g,a.index,law,loc,a.injective,r,h,?_,?_⟩
  · have b := v id
    rw [id_value P K hk] at b
    change _ ≤ cond (cross P W) m Prod.snd
    linarith only [b,cond_nn (cross P W) m (firstY id &ₘ Prod.snd)]
  · intro Y _ _ y
    letI : Nonempty (Fin (register P K)) := ⟨⟨0,hb⟩⟩
    have b := (cond_le (cross P W) m Prod.snd).trans (entropy_cap _ _)
    rw [Fintype.card_fin] at b
    have e : cond (cross P W) m Prod.snd ≤ rate P K := b.trans (rounding r).2
    change cond (cross P W) m (firstY y &ₘ Prod.snd) ≤ _
    linarith only [v y,e]

#print axioms lemma2
end DelayedInformation.Blocks

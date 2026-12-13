import Converse

/-! Exact finite time sharing on a latent source with visible input x.
No observation noise is available to the encoder. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω X Y U V : Type} [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype U] [Fintype V]
variable (P : Source Ω) (x : Ω → X) (y : Ω → Y)

def channels : Set Point := {p | ∃ (D : Type) (_ : Fintype D) (K : Ω → D → ℝ),
  Stoch K ∧ (∀ a b, x a = x b → K a = K b) ∧ pt P y K = p}

variable (K : Ω → U → ℝ) (L : Ω → V → ℝ) (a b : ℝ)

def chooseK (w : Ω) : U ⊕ V → ℝ := Sum.elim (fun u => a*K w u) (fun v => b*L w v)

omit [DecidableEq Ω] [Fintype Ω] in
theorem choose_stoch (h : Stoch K) (l : Stoch L) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1) :
    Stoch (chooseK K L a b) := by
  intro w
  constructor
  · rintro (u|v)
    · exact mul_nonneg ha ((h w).1 _)
    exact mul_nonneg hb ((l w).1 _)
  simp only [Fintype.sum_sum_type,chooseK,Sum.elim_inl,Sum.elim_inr,
    ← mul_sum,(h w).2,(l w).2,mul_one,e]

omit [DecidableEq Ω] in
theorem choose_value (e : a+b=1) :
    value P y (chooseK K L a b) = a * value P y K + b * value P y L := by
  have c (w : Y) (u : U) : DelayedInformation.joint P y (chooseK K L a b) w (.inl u) =
      a * DelayedInformation.joint P y K w u := by
    simp [DelayedInformation.joint,chooseK,mul_sum,mul_left_comm]
  have d (w : Y) (v : V) : DelayedInformation.joint P y (chooseK K L a b) w (.inr v) =
      b * DelayedInformation.joint P y L w v := by
    simp [DelayedInformation.joint,chooseK,mul_sum,mul_left_comm]
  have f (u : U) : out P (chooseK K L a b) (.inl u) = a * out P K u := by
    simp [out,chooseK,mul_sum,mul_left_comm]
  have g (v : V) : out P (chooseK K L a b) (.inr v) = b * out P L v := by
    simp [out,chooseK,mul_sum,mul_left_comm]
  have form {D : Type} [Fintype D] (M : Ω → D → ℝ) :
      residual P y M = ∑ u, ((∑ w, negMulLog (DelayedInformation.joint P y M w u))
        - negMulLog (out P M u)) := by rw [residual,sum_sub_distrib,sum_comm]
  simp only [value,form,Fintype.sum_sum_type,c,d,f,g,negMulLog_mul,
    sum_add_distrib,← sum_mul,← mul_sum,colSum,add_sub_add_left_eq_sub,
    ← mul_sub]
  linear_combination -(H P y)*e

omit [DecidableEq X] [Fintype X] in
theorem channels_convex : Convex ℝ (channels P x y) := by
  rintro _ ⟨U,_,K,hk,j,rfl⟩ _ ⟨V,_,L,hl,k,rfl⟩ a b ha hb e
  have l := choose_stoch K L a b hk hl ha hb e
  refine ⟨_,inferInstance,_,l,fun w z h => ?_,?_⟩
  · funext u
    cases u <;> simp [chooseK,j _ _ h,k _ _ h]
  apply Prod.ext
  · change rate P _ = a * rate P K + b * rate P L
    rw [← id_value _ _ l,← id_value _ _ hk,← id_value _ _ hl,choose_value _ _ _ _ _ _ e]
  exact choose_value P y _ _ _ _ e

#print axioms channels_convex
end DelayedInformation.Blocks

import LogIndex
import Refinement
import LowerReduction

/-! A finite independent design realising a stochastic kernel. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {X U Y D : Type} [Fintype X] [Fintype U] [Fintype Y] [Fintype D]
variable [DecidableEq U] [DecidableEq Y] [DecidableEq D]

def cross (P : Source X) (W : Source D) : Source (X × D) where
  p z := P.p z.1 * W.p z.2
  pos z := mul_pos (P.pos _) (W.pos _)
  total := by simp only [Fintype.sum_prod_type,← mul_sum,W.total,mul_one,P.total]

variable (P : Source X) (W : Source D)

omit [DecidableEq D] in
theorem avg_cross (f : X × D → ℝ) :
    avg (cross P W) f = ∑ x, P.p x * ∑ d, W.p d * f (x,d) := by
  simp only [avg,Fintype.sum_prod_type,cross,mul_sum,mul_assoc]

def leftDraw : Coordinate (cross P W) P where
  read := Prod.fst
  put z x := (x,z.2)
  read_put _ _ := rfl
  average := by
    intro g
    simp only [Fintype.sum_prod_type,cross]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [← sum_mul,← sum_mul,P.total,one_mul,mul_sum]
    exact sum_congr rfl fun x _ => by ring

def firstY (y : X → Y) (z : X × D) := y z.1
def simulated (f : X → D → U) (z : X × D) := f z.1 z.2

theorem design_free (y : X → Y) : cond (cross P W) (firstY y) Prod.snd = H P y := by
  have h := factor_entropy (leftDraw P W) Prod.snd y (fun _ _ => rfl)
  change H (cross P W) (firstY y &ₘ Prod.snd) = _ at h
  rw [cond,h,add_sub_cancel_right]

variable (K : X → U → ℝ) (f : X → D → U) (law : ∀ x, mass W (f x) = K x)

include law in
omit [DecidableEq D] in
theorem simulated_avg (g : X → U → ℝ) :
    avg (cross P W) (fun z => g z.1 (simulated f z)) = ∑ x, P.p x * ∑ u, K x u * g x u := by
  rw [avg_cross]
  apply sum_congr rfl
  intro x _
  simp only [simulated,weighted W (f x) (g x),law]

include law in
omit [DecidableEq D] in
theorem simulated_cond (y : X → Y) :
    cond (cross P W) (firstY y) (simulated f) = residual P y K := by
  have a (v : Y) (u : U) : mass (cross P W) (firstY y &ₘ simulated f) (v,u) =
      DelayedInformation.joint P y K v u := by
    have h := simulated_avg P W K f law (fun x w => if (y x,w) = (v,u) then 1 else 0)
    simpa only [avg,mass,cell,sum_filter,pair,firstY,DelayedInformation.joint,Prod.mk.injEq,
      ite_and,mul_ite,mul_one,mul_zero,← ite_sum_zero,Fintype.sum_ite_eq'] using h
  have b (u : U) : mass (cross P W) (simulated f) u = out P K u := by
    rw [← pair_sum (cross P W) (firstY y) (simulated f),← colSum P y K u]
    exact sum_congr rfl fun v _ => a v u
  simp only [cond,H,Fintype.sum_prod_type,a,b,residual]

variable [DecidableEq X]
omit [DecidableEq U] in
theorem id_value (hk : Stoch K) : value P id K = rate P K := by
  have a (x : X) : mass P id x = P.p x := by simp [mass,cell,sum_filter]
  have b (x : X) (u : U) : DelayedInformation.joint P id K x u = P.p x * K x u := by
    simp [DelayedInformation.joint,cell,sum_filter]
  have c (x : X) : (∑ u, negMulLog (P.p x * K x u)) =
      P.p x * (∑ u, negMulLog (K x u)) + (∑ u, K x u) * negMulLog (P.p x) := by
    simp only [negMulLog_mul,sum_add_distrib,← mul_sum,← sum_mul]
    exact add_comm _ _
  have norm (x) := (hk x).2
  simp only [value,H,a,residual,b,c,norm,one_mul,sum_add_distrib,rate]
  ring

#print axioms simulated_cond
end DelayedInformation.Blocks

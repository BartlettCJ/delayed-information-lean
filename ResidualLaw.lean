import ChannelBlock
import PrefixBounds

/-! Pointwise conditional information density for a simulated kernel.
The input is a supported world. Its visible part determines each row. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω U D Y : Type} [Fintype Ω] [DecidableEq Ω] [Fintype U] [DecidableEq U]
  [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
variable (P : Source Ω) (K : Ω → U → ℝ) (y : Ω → Y) (W : Source D) (f : Ω → D → U)

def remDensity (z : Ω) (u : U) :=
  log (K z u) + log (mass P y (y z)) - log (DelayedInformation.joint P y K (y z) u)

def remSpread := √(∑ x, P.p x * ∑ u, K x u *
    (rate P K - value P y K - remDensity P K y x u)^2)

def remInfo := residualInfo (cross P W) (firstY (id : Ω → Ω)) Prod.snd (firstY y) (simulated f)

variable (law : ∀ x, mass W (f x) = K x)
include law

omit [DecidableEq Ω] [DecidableEq D] [Fintype Y] in
theorem sim_pair (v : Y) (u : U) :
    mass (cross P W) (firstY y &ₘ simulated f) (v,u) =
      DelayedInformation.joint P y K v u := by
  have a (v : Y) (u : U) : mass (cross P W) (firstY y &ₘ simulated f) (v,u) =
      DelayedInformation.joint P y K v u := by
    have h := simulated_avg P W K f law (fun x w => if (y x,w) = (v,u) then 1 else 0)
    simpa only [avg,mass,cell,sum_filter,pair,firstY,DelayedInformation.joint,Prod.mk.injEq,
      ite_and,mul_ite,mul_one,mul_zero,← ite_sum_zero,Fintype.sum_ite_eq'] using h
  exact a v u

omit [DecidableEq D] in
theorem sim_output (u : U) : mass (cross P W) (simulated f) u = out P K u := by
  rw [← pair_sum (cross P W) (firstY (id : Ω → Ω)) (simulated f),← colSum P id K u]
  exact sum_congr rfl fun v _ => sim_pair P K id W f law v u

omit [DecidableEq D] in
theorem sim_density (z : Ω × D) :
    ci (cross P W) (firstY (id : Ω → Ω)) (simulated f) z =
      surprise P id z.1 - density P K z.1 (simulated f z) := by
  have pos : 0 < K z.1 (simulated f z) := by
    rw [← law]
    exact mass_here W (f z.1) z.2
  have e : DelayedInformation.joint P id K z.1 (simulated f z) =
      P.p z.1 * K z.1 (simulated f z) := by simp [DelayedInformation.joint,cell,sum_filter]
  rw [ci_eq]
  unfold surprise density
  erw [sim_pair P K id W f law z.1 (simulated f z),sim_output P K W f law,e,
    log_mul (P.pos _).ne' pos.ne',show mass P id (id z.1) = P.p z.1 by simp [mass,cell,sum_filter]]
  ring

omit [DecidableEq D] [Fintype Y] in
theorem sim_cond_density (z : Ω × D) :
    ci (cross P W) (firstY y) (simulated f) z =
      log (out P K (simulated f z)) - log (DelayedInformation.joint P y K (y z.1) (simulated f z)) := by
  rw [ci_eq]
  unfold surprise
  erw [sim_pair P K y W f law (y z.1) (simulated f z),sim_output P K W f law]
  ring

omit [Fintype Y] in
theorem rem_density (z : Ω × D) : remInfo P y W f z = remDensity P K y z.1 (simulated f z) := by
  let X := firstY (D:=D) (id : Ω → Ω)
  let Y' := firstY (D:=D) y
  have l := ci_chain (cross P W) Y' X Prod.snd z (fun _ _ e _ => congrArg y e)
  have r := ci_chain (cross P W) Y' X (simulated f) z (fun _ _ e _ => congrArg y e)
  have a := ci_same (cross P W) X (Y' &ₘ simulated f) (simulated f &ₘ Y')
    (by simp [pair,and_comm]) z
  rw [a] at r
  unfold X Y' at l r
  rw [first_info,first_info] at l
  rw [sim_density P K W f law,sim_cond_density P K y W f law] at r
  unfold remInfo residualInfo remDensity
  unfold density at r
  unfold surprise at r l
  linarith only [l,r]

theorem rem_mean : avg (cross P W) (remInfo P y W f) = rate P K - value P y K := by
  have a (z) : remInfo P y W f z =
      density P K z.1 (simulated f z) - surprise P y z.1 +
        ci (cross P W) (firstY y) (simulated f) z := by
    rw [rem_density P K y W f law,sim_cond_density P K y W f law]
    unfold remDensity density surprise
    ring
  have b : avg (cross P W) (fun z => surprise P y z.1) = H P y := by
    rw [avg_cross,expand]
    simp only [← sum_mul,W.total,one_mul,surprise]
  rw [funext a,avg_add,avg_sub,b,ci_avg,simulated_cond P W K f law,
    simulated_avg P W K f law (density P K),density_mean,value]
  ring

theorem rem_deviation :
    deviation (cross P W) (remInfo P y W f) (avg (cross P W) (remInfo P y W f)) =
      remSpread P K y := by
  rw [rem_mean P K y W f law]
  unfold deviation second remSpread
  simp_rw [rem_density P K y W f law]
  rw [simulated_avg P W K f law (fun x u => (rate P K - value P y K - remDensity P K y x u)^2)]

#print axioms rem_deviation
end DelayedInformation.Blocks

import Design

/-! Information density under the realised product law. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω X U D : Type} [Fintype Ω] [Fintype X] [Fintype U] [Fintype D]

theorem mean_abs (P : Source Ω) (g : Ω → ℝ) :
    avg P (fun x => |g x|) ≤ √(second P g) := by
  let m := avg P (fun x => |g x|)
  have h := avg_nn P (g := fun x => g x ^ 2 - 2*m*|g x| + m^2)
    (fun x => by
      change 0 ≤ g x ^ 2 - 2*m*|g x| + m^2
      have k := sq_nonneg (|g x| - m)
      rw [sub_sq,sq_abs] at k
      linarith only [k])
  rw [avg_add,avg_const,avg_sub,avg_scale] at h
  apply le_sqrt_of_sq_le
  unfold second
  unfold m at h
  linarith only [h]

theorem half_sd (P : Source Ω) (g : Ω → ℝ) (e : avg P g = 0) :
    plus P g ≤ √(second P g)/2 := by
  have a (x : Ω) : 2*max (g x) 0 = |g x| + g x := by
    rcases le_total (g x) 0 with h|h
    · rw [abs_of_nonpos h,max_eq_right h]; ring
    · rw [abs_of_nonneg h,max_eq_left h]; ring
  have v : 2*plus P g = avg P (fun x => |g x|) := by
    unfold plus
    rw [← avg_scale]
    simp_rw [a]
    rw [avg_add,e,add_zero]
  linarith only [v,mean_abs P g]

variable (P : Source X) (K : X → U → ℝ)

def density (x : X) (u : U) := log (K x u) - log (out P K u)
def spread := √(∑ x, P.p x * ∑ u, K x u * (density P K x u - rate P K)^2)

theorem density_mean :
    (∑ x, P.p x * ∑ u, K x u * density P K x u) = rate P K := by
  simp only [density,mul_sub,sum_sub_distrib]
  have h : (∑ x, P.p x * ∑ u, K x u * log (out P K u)) =
      ∑ u, out P K u * log (out P K u) := by
    simp only [out,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  rw [h]
  simp only [rate,negMulLog_def,neg_mul,sum_neg_distrib,mul_neg]
  ring

theorem out_norm (hk : Stoch K) : ∑ u, out P K u = 1 := by
  have e x := (hk x).2
  unfold out
  rw [sum_comm]
  simp only [← mul_sum,e,mul_one,P.total]

theorem out_pos (hk : Stoch K) (x : X) (u : U) (h : 0 < K x u) : 0 < out P K u :=
  (mul_pos (P.pos _) h).trans_le (single_le_sum
    (f:=fun a => P.p a * K a u) (fun a _ => mul_nonneg (P.pos a).le ((hk a).1 _)) (mem_univ x))

variable [DecidableEq U] (W : Source D) (f : X → D → U)

theorem excess_mean (law : ∀ x, mass W (f x) = K x) :
    (∑ x, P.p x * ∑ u, K x u * max (density P K x u - rate P K) 0) ≤ spread P K/2 := by
  let g := fun z : X × D => density P K z.1 (simulated f z) - rate P K
  have m : avg (cross P W) g = 0 := by
    unfold g
    rw [avg_sub,avg_const,simulated_avg P W K f law (density P K),density_mean,sub_self]
  have a := half_sd (cross P W) g m
  unfold plus second g at a
  rw [simulated_avg P W K f law (fun x u => max (density P K x u - rate P K) 0),
      simulated_avg P W K f law (fun x u => (density P K x u - rate P K)^2)] at a
  exact a

#print axioms excess_mean
end DelayedInformation.Blocks

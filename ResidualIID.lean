import ResidualLaw

/-! Scaling all three dispersions without any asymptotic assumption. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω U D Y : Type} [Fintype Ω] [DecidableEq Ω] [Fintype U] [DecidableEq U]
  [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
variable (P : Source Ω) (K : Ω → U → ℝ) (y : Ω → Y) (W : Source D) (f : Ω → D → U)

variable (n : ℕ)

omit [DecidableEq Ω] [Fintype U] [DecidableEq U] [Fintype Y] in
theorem repeat_joint_mass (v : Block n Y) (u : Block n U) :
    DelayedInformation.joint (iid P n) (repeatMap y n) (repeatK K n) v u =
      ∏ i, DelayedInformation.joint P y K (v i) (u i) := by
  simp only [DelayedInformation.joint,cell,sum_filter,iid,independent,repeatK,together]
  rw [Fintype.prod_sum (fun k x => if y x = v k then P.p x * K x (u k) else 0)]
  apply sum_congr rfl
  intro x _
  simp only [prod_ite_zero,mem_univ,forall_true_left,repeatMap,funext_iff,prod_mul_distrib]

theorem repeat_remSpread (hk : Stoch K) :
    remSpread (iid P n) (repeatK K n) (repeatMap y n) = √(n:ℝ) * remSpread P K y := by
  obtain ⟨D,fin,de,W,f,_,t⟩ := lemma2 P K hk
  let g := fun z : Ω × D => rate P K - value P y K - remDensity P K y z.1 (simulated f z)
  have hz : avg (cross P W) g = 0 := by
    unfold g
    simp_rw [← rem_density P K y W f t.law]
    rw [avg_sub,avg_const,rem_mean P K y W f t.law,sub_self]
  let b := fun x : Block n Ω => collect (fun j => f (x j))
  have eq (z : Block n Ω × Block n D) :
      rate (iid P n) (repeatK K n) - value (iid P n) (repeatMap y n) (repeatK K n) -
        remDensity (iid P n) (repeatK K n) (repeatMap y n) z.1 (simulated b z) =
      ∑ k, g (z.1 k,z.2 k) := by
    have pos (j : Fin n) : 0 < K (z.1 j) (f (z.1 j) (z.2 j)) := by
      rw [← t.law (z.1 j)]
      exact mass_here _ _ _
    have pj (j : Fin n) : 0 < DelayedInformation.joint P y K (y (z.1 j)) (f (z.1 j) (z.2 j)) := by
      rw [← sim_pair P K y W f t.law]
      exact mass_here (cross P W) (firstY y &ₘ simulated f) (z.1 j,z.2 j)
    rw [repeat_rate P K n hk,repeat_value P K n hk,remDensity,repeat_mass,repeat_joint_mass]
    simp only [b,simulated,collect,repeatMap,repeatK,together]
    rw [Real.log_prod _ _ (fun j _ => (pos j).ne'),
      Real.log_prod _ _ (fun j _ => (mass_here P y (z.1 j)).ne'),
      Real.log_prod _ _ (fun j _ => (pj j).ne')]
    simp only [g,remDensity,simulated,sum_sub_distrib,sum_add_distrib,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold remSpread
  rw [← simulated_avg (iid P n) (iid W n) (repeatK K n) b (repeat_law K n W f t.law)
    (fun x u => (rate (iid P n) (repeatK K n) - value (iid P n) (repeatMap y n) (repeatK K n) -
      remDensity (iid P n) (repeatK K n) (repeatMap y n) x u)^2)]
  simp_rw [eq]
  rw [cross_walk P n W g hz,Real.sqrt_mul (Nat.cast_nonneg n)]
  unfold second g
  rw [simulated_avg P W K f t.law (fun x u => (rate P K - value P y K - remDensity P K y x u)^2)]

omit [DecidableEq Ω] in
theorem visible_spread :
    √(variance (iid P n) (repeatMap y n)) = √(n:ℝ)*√(variance P y) := by
  have h := (walk_moments P (noise P y) (noise_zero P y) (univ : Finset (Fin n))).2.1
  rw [card_univ,Fintype.card_fin] at h
  unfold variance second
  have e : noise (iid P n) (repeatMap y n) = walk (noise P y) univ := by
    funext x
    rw [noise,repeat_entropy,repeat_center]
  rw [e,h,sqrt_mul (Nat.cast_nonneg n)]

omit [DecidableEq Ω] in
theorem first_deviation :
    deviation (cross P W) (ci (cross P W) (firstY y) Prod.snd)
      (cond (cross P W) (firstY y) Prod.snd) = √(variance P y) := by
  unfold deviation second
  simp_rw [first_info P W,design_free]
  rw [avg_cross]
  simp only [← sum_mul,W.total,one_mul,variance,second,avg,noise,sub_sq_comm]

#print axioms repeat_remSpread
#print axioms visible_spread
end DelayedInformation.Blocks

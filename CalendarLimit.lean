import Coefficient

/-! Convergence of both attained minimum costs per unit scale. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

open Filter Topology

theorem sqrt_limit (v C : ℝ) (u : ℕ → ℝ)
    (b : ∀ m : ℕ, 0 < m → m*v ≤ u m ∧ u m ≤ m*v + √(m:ℝ)*C) :
    Tendsto (fun m => u m / m) atTop (𝓝 v) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨N,h⟩ := exists_nat_gt ((C/ε)^2)
  refine ⟨N,fun m hm => ?_⟩
  have e := h.trans_le (Nat.cast_le.mpr hm)
  have pos := lt_of_le_of_lt (sq_nonneg _) e
  have p := (b m (Nat.cast_pos.mp pos))
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀' pos).mpr p.1)),
    sub_lt_iff_lt_add,div_lt_iff₀' pos,mul_add,add_comm]
  have r : C/ε < √(m:ℝ) := by
    nlinarith [sq_sqrt pos.le,sqrt_nonneg (m:ℝ)]
  have l := mul_lt_mul_of_pos_left ((div_lt_iff₀ he).mp r) (sqrt_pos.mpr pos)
  rw [← mul_assoc,mul_self_sqrt pos.le] at l
  exact p.2.trans_lt (add_lt_add_left l _)

variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ω X Y : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
variable (P : ∀ i, Source (Ω i)) (x : ∀ i, Ω i → X i) (y : ∀ i, Ω i → Y i)
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
variable (g : (∀ i, Ω i) → A) (f : (∀ i, Ω i) → D)
variable {T : ℕ} (τ : Clock ι T)
variable (n : ι → ℕ) (c h κ B : ℕ → ℝ)
variable {U : ι → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  (K : ∀ i, Ω i → U i → ℝ)
  (w : ∀ i, Window (n i * rate (P i) (K i)) (n i * H (P i) (x i))
    (n i * (rate (P i) (K i) - value (P i) (y i) (K i))))

theorem theorem1_limit (nb : ∀ t, 0 ≤ B t)
    (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t)
    (sync : ∀ i, (w i).T = T ∧ (w i).a = τ.a i ∧ (w i).d = τ.d i)
    (fit : ∀ t, t ≤ T → ∑ i, (w i).V t ≤ B t)
    (st : ∀ i, Stoch (K i)) (read : ∀ i a b, x i a = x i b → K i a = K i b)
    (best : ∀ z ∈ τ.ordinary P x y n c h κ B, (∑ i, scheduleCost (w i) c h κ) ≤ z)
    (sep ceil : Bool) :
    Tendsto (fun m : ℕ => sInf (τ.sampled P x y n c h κ B m sep ceil) / m) atTop
      (𝓝 (∑ i, scheduleCost (w i) c h κ)) := by
  apply sqrt_limit _ (coefficient P x y n c h K w)
  intro m hm
  obtain ⟨_,J,L,u,v,a,b,l⟩ := theorem1 P x y τ n c h κ B K w m hm nb hc hh hk
    sync fit st read best ceil
  have e := l.trans (add_le_add le_rfl (finiteError_sqrt P x y n c h K w m hm hc))
  cases sep
  · rw [u.csInf_eq]
    exact ⟨a,b.trans e⟩
  rw [v.csInf_eq]
  exact ⟨a.trans b,e⟩

#print axioms theorem1_limit
end DelayedInformation.Blocks

import VisibleCompact
import RealMinimum
import CalendarLimit

/-! The ordinary schedule and all operational comparisons without
any supplied optimiser. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ω X Y : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
variable (P : ∀ i, Source (Ω i)) (x : ∀ i, Ω i → X i) (y : ∀ i, Ω i → Y i)
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
variable (g : (∀ i, Ω i) → A) (f : (∀ i, Ω i) → D)
variable {T : ℕ} (τ : Clock ι T)
variable (n : ι → ℕ) (c h κ B : ℕ → ℝ)

omit [∀ i, DecidableEq (Ω i)] in
theorem ordinary_min (nb : ∀ t, 0 ≤ B t) :
    IsLeast (τ.ordinary P x y n c h κ B) (sInf (τ.ordinary P x y n c h κ B)) := by
  apply Clock.plans_min
  · exact fun _ => channels_compact _ _ _
  · exact fun i => ⟨Unit,inferInstance,_,code_ok (fun _ => ()),fun _ _ _ => rfl,
      code_zero (P i) (y i) ()⟩
  · exact fun _ => H_nn _ _
  exact nb

open Filter Topology

theorem theorem1_attained (nb : ∀ t, 0 ≤ B t) (hc : ∀ t, 0 ≤ c t)
    (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t) :
    let V := sInf (τ.ordinary P x y n c h κ B)
    IsLeast (τ.ordinary P x y n c h κ B) V ∧
    ∃ C : ℝ, (∀ m : ℕ, 0 < m → ∀ ceil, ∃ J L,
      IsLeast (τ.sampled P x y n c h κ B m false ceil) J ∧
      IsLeast (τ.sampled P x y n c h κ B m true ceil) L ∧
      m*V ≤ J ∧ J ≤ L ∧ L ≤ m*V + √(m:ℝ)*C) ∧
    ∀ sep ceil, Tendsto (fun m : ℕ => sInf (τ.sampled P x y n c h κ B m sep ceil) / m)
      atTop (𝓝 V) := by
  classical
  intro V
  have opt := ordinary_min P x y τ n c h κ B nb
  refine ⟨opt,?_⟩
  obtain ⟨p,mem,w,sync,fit,e⟩ := opt.1
  unfold channels at mem
  simp only [Set.mem_setOf_eq] at mem
  choose U inst K st read eq using mem
  have f := funext eq
  subst p
  rw [show V = _ from e.symm]
  have best : ∀ z ∈ τ.ordinary P x y n c h κ B, (∑ i, scheduleCost (w i) c h κ) ≤ z :=
    fun _ l => e.le.trans (opt.2 l)
  refine ⟨coefficient P x y n c h K w,?_,theorem1_limit P x y τ n c h κ B K w nb hc hh hk
    sync fit st read best⟩
  intro m hm ceil
  obtain ⟨_,J,L,u,v,a,b,l⟩ := theorem1 P x y τ n c h κ B K w m hm nb hc hh hk
    sync fit st read best ceil
  exact ⟨J,L,u,v,a,b,l.trans (add_le_add le_rfl (finiteError_sqrt _ _ _ _ _ _ _ _ m hm hc))⟩

#print axioms theorem1_attained
end DelayedInformation.Blocks

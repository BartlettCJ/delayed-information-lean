import PoolSplit

/-! Equality of optimal values, with an actual optimiser for the
pooled programme at the minimum admissible deposits. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks


structure ExactGraph (A : Set Point) (s : ℝ) (f : ℝ → ℝ) : Prop where
  top : ∀ r, 0 ≤ r → r ≤ s → (r,f r) ∈ A ∧ f r ≤ r
  bound : ∀ p ∈ A, p.2 ≤ f p.1

namespace Clock
variable {ι : Type} [Fintype ι] [LinearOrder ι] {T : ℕ} (τ : Clock ι T)
    (n : ι → ℕ) (H₀ : ι → ℝ) (A : ι → Set Point) (c h κ B : ℕ → ℝ)
variable (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t)

def need (f : ι → ℝ → ℝ) (z : Front n H₀) (i : ι) := n i * (z.1 i - f i (z.1 i))

omit [Fintype ι] [LinearOrder ι] in
theorem rates (hn : ∀ i, 0 < n i) (z : Front n H₀) (i : ι) :
    0 ≤ z.1 i ∧ z.1 i ≤ H₀ i := by
  have l : (0:ℝ) < n i := by exact_mod_cast hn i
  have r := (z.2 i).nn (z.2 i).d
  rw [(z.2 i).last] at r
  exact ⟨nonneg_of_mul_nonneg_right r l,
    le_of_mul_le_mul_left (le_trans ((z.2 i).live _ (z.2 i).dates le_rfl).1
      ((z.2 i).live _ (z.2 i).dates le_rfl).2) l⟩

theorem pool_min (hn : ∀ i, 0 < n i) (nb : ∀ t, 0 ≤ B t)
    (f : ι → ℝ → ℝ) (graph : ∀ i, ExactGraph (A i) (H₀ i) (f i))
    {V : ℝ} (opt : IsLeast (τ.plans n H₀ A c h κ B) V) :
    ∃ z q, Ledger.Opt (τ.pool n H₀ c h κ B hc hh hk) (need n H₀ f) z q ∧
      Ledger.total (τ.pool n H₀ c h κ B hc hh hk) (need n H₀ f) z q = V := by
  let M := τ.pool n H₀ c h κ B hc hh hk
  have atRate (z : Front n H₀) (i : ι) := (graph i).top _ (rates n H₀ hn z i).1
    (rates n H₀ hn z i).2
  have lower (y r) (u : Ledger.feasible M (need n H₀ f) y r) :
      V ≤ Ledger.total M (need n H₀ f) y r :=
    opt.2 (τ.split_pool n H₀ A c h κ B hc hh hk y r nb f
      (fun i => (atRate y i).1) (fun i => (atRate y i).2) u)
  obtain ⟨p,hp,w,sw,fit,e⟩ := opt.1
  let k := fun i => (n i:ℝ) * ((p i).1 - (p i).2)
  obtain ⟨z,q,hz,u,d⟩ := τ.join_pool n H₀ c h κ B hc hh hk k (fun i => (p i).1) w sw fit
  have nn (i) : 0 ≤ need n H₀ f z i :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (atRate z i).2)
  have small (i) : need n H₀ f z i ≤ k i := by
    rw [need,hz]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left ((graph i).bound _ (hp i)) _)
      (Nat.cast_nonneg _)
  obtain ⟨r,v,le⟩ := Ledger.normalize M z k _ q nn small u.2
  have ok : Ledger.feasible M (need n H₀ f) z r := ⟨u.1,v⟩
  have up : Ledger.total M (need n H₀ f) z r ≤ V :=
    (add_le_add (le_refl (M.base z)) le).trans (d.trans e).le
  exact ⟨z,r,⟨ok,fun y t a => up.trans (lower y t a)⟩,le_antisymm up (lower z r ok)⟩

#print axioms pool_min
end Clock
end DelayedInformation.Blocks

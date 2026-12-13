import PooledPrices

/-! A single choice of optimal channels with the exact finite error
for every scale, both support charges and both limits. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

open Filter Topology
variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ω X Y : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
variable (P : ∀ i, Source (Ω i)) (x : ∀ i, Ω i → X i) (y : ∀ i, Ω i → Y i)
variable {T : ℕ} (τ : Clock ι T)
variable (n : ι → ℕ) (c h κ B : ℕ → ℝ)

set_option maxHeartbeats 900000 in
theorem theorem1_finite (hn : ∀ i, 0 < n i) (nb : ∀ t, 0 ≤ B t) (hc : ∀ t, 0 ≤ c t)
    (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t) :
    let V := sInf (τ.ordinary P x y n c h κ B)
    IsLeast (τ.ordinary P x y n c h κ B) V ∧
    ∃ (U : ι → Type) (_ : ∀ i, Fintype (U i)) (_ : ∀ i, DecidableEq (U i))
      (K : ∀ i, Ω i → U i → ℝ)
      (w : ∀ i, Window (n i * rate (P i) (K i)) (n i * H (P i) (x i))
        (n i * (rate (P i) (K i) - value (P i) (y i) (K i)))),
      (∀ i, Stoch (K i)) ∧ (∀ i a b, x i a = x i b → K i a = K i b) ∧
      (∀ i, value (P i) (y i) (K i) =
        best (channels (P i) (x i) (y i)) (rate (P i) (K i))) ∧
      (∀ i, (w i).T = T ∧ (w i).a = τ.a i ∧ (w i).d = τ.d i) ∧
      (∀ t ≤ T, ∑ i, (w i).V t ≤ B t) ∧ (∑ i, scheduleCost (w i) c h κ) = V ∧
      (∀ m : ℕ, 0 < m → ∀ ceil, ∃ J L,
        IsLeast (τ.sampled P x y n c h κ B m false ceil) J ∧
        IsLeast (τ.sampled P x y n c h κ B m true ceil) L ∧
        m*V ≤ J ∧ J ≤ L ∧ L ≤ m*V + finiteError P x y n c h K w m) ∧
      ∀ sep ceil, Tendsto (fun m : ℕ => sInf (τ.sampled P x y n c h κ B m sep ceil) / m)
        atTop (𝓝 V) := by
  classical
  intro V
  let H₀ := fun i => H (P i) (x i)
  let A := fun i => channels (P i) (x i) (y i)
  let f := fun i => best (A i)
  let A' := fun i => {p : Point | p ∈ A i ∧ p.2 = f i p.1}
  have opt := ordinary_min P x y τ n c h κ B nb
  obtain ⟨z,q,u,d⟩ := theorem1_pool P x y τ n c h κ B hn nb hc hh hk
  have top (i) := (visible_graph (P i) (x i) (y i)).top (z.1 i)
    (Clock.rates n H₀ hn z i).1 (Clock.rates n H₀ hn z i).2
  have split : V ∈ τ.plans n H₀ A' c h κ B := by
    rw [show V = _ from d.symm]
    exact τ.split_pool n H₀ A' c h κ B hc hh hk z q nb f
      (fun i => ⟨(top i).1,rfl⟩) (fun i => (top i).2) u.ok
  obtain ⟨p,mem,w,sync,fit,e⟩ := split
  have channel (i) : p i ∈ channels (P i) (x i) (y i) := (mem i).1
  unfold channels at channel
  simp only [Set.mem_setOf_eq] at channel
  choose U inst K st read eq using channel
  have he := funext eq
  subst p
  have low : ∀ z ∈ τ.ordinary P x y n c h κ B, (∑ i, scheduleCost (w i) c h κ) ≤ z :=
    fun _ l => e.le.trans (opt.2 l)
  refine ⟨opt,U,inst,fun _ => Classical.decEq _,K,w,st,read,fun i => (mem i).2,sync,fit,e,?_⟩
  rw [← e]
  refine ⟨?_,theorem1_limit P x y τ n c h κ B K w nb hc hh hk sync fit st read low⟩
  intro m hm ceil
  exact (theorem1 P x y τ n c h κ B K w m hm nb hc hh hk sync fit st read low ceil).2

#print axioms theorem1_finite
end DelayedInformation.Blocks

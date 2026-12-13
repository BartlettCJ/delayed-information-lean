import PathSpace

/-! Real plan costs form a compact image and attain their lower bound. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

namespace Clock
variable {ι : Type} [Fintype ι] [LinearOrder ι] {T : ℕ} (τ : Clock ι T)
    (n : ι → ℕ) (H₀ : ι → ℝ) (A : ι → Set Point) (c h κ B : ℕ → ℝ)

def objective (z : Paths ι) :=
  ∑ i, ∑ t ∈ range T, (c t * (z.2 i t + (if t = τ.a i then n i * H₀ i else 0) -
    z.2 i (t+1) - (if t = τ.d i then n i * (z.1 i).1 -
      n i * ((z.1 i).1 - (z.1 i).2) else 0)) + (h t+κ t) * z.2 i (t+1))

theorem objective_cont : Continuous (τ.objective n H₀ c h κ) := by
  unfold objective
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun t _ => ?_
  split_ifs <;> fun_prop

def asWindow (z : Paths ι) (hz : z ∈ τ.paths n H₀ A B) (i : ι) :
    Window (n i * (z.1 i).1) (n i * H₀ i) (n i * ((z.1 i).1 - (z.1 i).2)) :=
  let u := hz.2.2 i
  ⟨T,τ.a i,τ.d i,z.2 i,τ.dates i,τ.valid i,u.1,u.2.1,u.2.2.1,u.2.2.2.1,
    u.2.2.2.2.1,u.2.2.2.2.2.1,u.2.2.2.2.2.2⟩

theorem objective_image : τ.plans n H₀ A c h κ B =
    τ.objective n H₀ c h κ '' τ.paths n H₀ A B := by
  ext b
  constructor
  · rintro ⟨p,m,w,sync,fit,rfl⟩
    refine ⟨(p,fun i => (w i).V),⟨m,fit,?_⟩,?_⟩
    · intro i
      obtain ⟨e,a,d⟩ := sync i
      rw [← a,← d,← e]
      exact ⟨(w i).nn,(w i).idle,(w i).finish,(w i).last,(w i).live,(w i).after,(w i).falling⟩
    simp only [objective,scheduleCost,scheduledLoss,(sync _).1,(sync _).2.1,(sync _).2.2]
  rintro ⟨z,hz,rfl⟩
  exact ⟨z.1,hz.1,τ.asWindow n H₀ A B z hz,fun _ => ⟨rfl,rfl,rfl⟩,hz.2.1,rfl⟩

theorem plans_min (ca : ∀ i, IsCompact (A i)) (za : ∀ i, (0,0) ∈ A i)
    (nn : ∀ i, 0 ≤ H₀ i) (nb : ∀ t, 0 ≤ B t) :
    IsLeast (τ.plans n H₀ A c h κ B) (sInf (τ.plans n H₀ A c h κ B)) := by
  rw [objective_image]
  have k := (τ.paths_compact n H₀ A B ca nb).image (τ.objective_cont n H₀ c h κ)
  exact k.isLeast_sInf ((τ.paths_nonempty n H₀ A B za nn nb).image _)

#print axioms plans_min
end Clock
end DelayedInformation.Blocks

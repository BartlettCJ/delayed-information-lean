import ResidualBins

/-! Specialisation to the information threshold, including ties. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
variable (P : Source Ω) (t : ℝ) {M : ℕ}
def light := univ.filter (fun x => t < -log (P.p x))
def lightMass := ∑ x ∈ light P t, P.p x
def D (M : ℕ) := tail P id t + lightMass P t * (t-log M) + lightMass P t * log (lightMass P t)

theorem threshold (hm : 0 < M) (hq : 0 < lightMass P t) :
    profile P (light P t) M = D P t M := by
  have e : tail P id t = ∑ x ∈ light P t, P.p x * (-log (P.p x) - t) := by
    simp only [tail,surprise,id_eq,atom_mass,light,sum_filter]
    apply sum_congr rfl
    intro x _
    split
    next h => rw [max_eq_left (sub_nonneg.mpr h.le)]
    next h => rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h)),mul_zero]
  unfold D
  rw [e]
  change (∑ x ∈ light P t, P.p x * (log (lightMass P t / M) - log (P.p x))) = _
  rw [log_div hq.ne' (by positivity : (M:ℝ) ≠ 0)]
  unfold lightMass
  simp only [mul_sub,mul_neg,sum_sub_distrib,sum_neg_distrib,← sum_mul]
  ring

theorem lemma4 (hm : 0 < M) (hq : 0 < lightMass P t) :
    let a := ((light P t)ᶜ).card
    let q := lightMass P t
    let s := ∑ x ∈ light P t, P.p x ^ 2
    let k := M-a
    D P t M ≤ loss P id (Fin M) ∧
      (0 < k → loss P id (Fin M) - D P t M ≤
        q * log (M / (k:ℝ) + M * (1-1/(k:ℝ)) * s / q^2)) := by
  rw [← threshold P t hm hq]
  refine ⟨lower_bins _ _ hm hq,?_⟩
  intro hk
  exact upper_bins P (light P t) hm hk (by omega) hq

#print axioms lemma4
end DelayedInformation.Blocks

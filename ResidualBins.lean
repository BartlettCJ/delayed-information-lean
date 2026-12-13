import Collision
import Light

/-! Heavy atoms and residual bins, Lemma 4. All bounds are
finite. The light set may be an arbitrary subset of the support. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
variable (P : Source Ω) (A : Finset Ω) {M k : ℕ}

def profile (M : ℕ) :=
  ∑ x ∈ A, P.p x * (log ((∑ u ∈ A, P.p u) / M) - log (P.p x))

theorem lower_bins (hm : 0 < M) (hq : 0 < ∑ x ∈ A, P.p x) :
    profile P A M ≤ loss P id (Fin M) := by
  letI : Nonempty (Fin M) := ⟨⟨0,hm⟩⟩
  obtain ⟨g,e⟩ := loss_attained P id (Fin M)
  rw [e,Function.comp_id]
  have u := Light.aggregation_lower P.p g P.pos A hq
  rw [Fintype.card_fin] at u
  have a : H P id = Light.entropy P.p := by
    simp only [H,atom_mass,Light.entropy,negMulLog,neg_mul,sum_neg_distrib]
  have b : H P g = Light.entropy (Light.mass P.p g) := by
    simp only [H,mass,cell,Light.entropy,Light.mass,negMulLog,neg_mul,sum_neg_distrib]
  rw [a,b]
  exact u

omit [DecidableEq Ω] in
theorem log_average (v : Ω → ℝ) (hv : ∀ x, 0 < v x) {c : ℝ} (hc : 0 < c)
    (h : ∑ x ∈ A, P.p x * v x ≤ (∑ x ∈ A, P.p x) * c) :
    (∑ x ∈ A, P.p x * log (v x)) ≤ (∑ x ∈ A, P.p x) * log c := by
  have each (x : Ω) (_ : x ∈ A) :
      c * (P.p x * log (v x)) ≤ c * (P.p x * log c) + (P.p x * v x - P.p x * c) := by
    have l := log_le_sub_one_of_pos (div_pos (hv x) hc)
    rw [log_div (hv x).ne' hc.ne'] at l
    have u := mul_le_mul_of_nonneg_right l hc.le
    rw [sub_mul _ 1,div_mul_cancel₀ _ hc.ne'] at u
    linarith only [mul_le_mul_of_nonneg_left u (P.pos x).le]
  have e := sum_le_sum each
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_mul,sum_sub_distrib,← sum_mul] at e
  exact (mul_le_mul_iff_of_pos_left hc).mp (by linarith only [h,e])

theorem upper_bins (hm : 0 < M) (hk : 0 < k) (size : (Aᶜ).card + k = M)
    (hq : 0 < ∑ x ∈ A, P.p x) :
    let q := ∑ x ∈ A, P.p x
    let s := ∑ x ∈ A, (P.p x)^2
    loss P id (Fin M) - profile P A M ≤ q * log (M / (k:ℝ) + M * (1-1/(k:ℝ)) * s / q^2) := by
  let q := ∑ x ∈ A, P.p x
  let s := ∑ x ∈ A, (P.p x)^2
  let c := q / k + (1-1/(k:ℝ))*s/q
  have pq : 0 < q := hq
  have pm : (0:ℝ) < M := by exact_mod_cast hm
  have pk : (0:ℝ) < k := by exact_mod_cast hk
  have nk : (1:ℝ) ≤ k := by exact_mod_cast hk
  have u : 0 ≤ 1-1/(k:ℝ) := sub_nonneg.mpr ((div_le_one pk).mpr nk)
  have ns : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have pc : 0 < c := add_pos_of_pos_of_nonneg (div_pos pq pk)
    (div_nonneg (mul_nonneg u ns) pq.le)
  obtain ⟨g,h⟩ := collision P A hk
  let f := isolate A g
  let v := fun x => mass P f (f x)
  have vc : ∑ x ∈ A, P.p x * v x ≤ (∑ x ∈ A, P.p x) * c := by
    apply h.trans
    change q^2 / k + (1 - 1/(k:ℝ)) * s ≤ q*c
    unfold c
    rw [mul_add,mul_div_cancel₀ _ pq.ne',← mul_div_assoc,← sq]
  have avg := log_average P A v (mass_here P f) pc vc
  have eq : H P id - H P f = ∑ x ∈ A, P.p x * (log (v x) - log (P.p x)) := by
    rw [expand,expand,← sum_sub_distrib]
    refine (sum_subset (subset_univ A) ?_).symm.trans ?_
    · intro x _ hx
      simp only [id_eq,atom_mass,f,isolated P A g x hx,sub_self]
    · apply sum_congr rfl
      intro x _
      simp only [id_eq,atom_mass,v]
      ring
  have card : Fintype.card (Cells A k) = M := by
    simp only [Cells,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin,size]
  let e := Fintype.equivFinOfCardEq card
  have opt := loss_map P id (e ∘ f)
  rw [Function.comp_id,sameH P (e ∘ f) f (fun _ _ => e.injective.eq_iff),eq] at opt
  have ratio : (M:ℝ)/k + M*(1-1/(k:ℝ))*s/q^2 = c / (q/M) := by
    unfold c
    field_simp
    ring
  change _ ≤ q * log ((M:ℝ)/k + M*(1-1/(k:ℝ))*s/q^2)
  rw [ratio,log_div pc.ne' (div_pos pq pm).ne']
  apply (sub_le_sub opt (le_refl (profile P A M))).trans
  unfold profile
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  unfold q at *
  linarith only [avg]

#print axioms lower_bins
#print axioms upper_bins
end DelayedInformation.Blocks

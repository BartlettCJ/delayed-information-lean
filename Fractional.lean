import ResidualBins
import AllocationBounds

/-! Fractional tail selection for heterogeneous jobs. The weights are
used in the inequality only. The code itself remains deterministic. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω : Type} [Fintype Ω] (P : Source Ω) (w : Ω → ℝ)

def selected (q : ℝ) :=
  (∑ x, (w x * P.p x) * (-log (P.p x))) + q * log q

variable [DecidableEq Ω]

theorem fractional_loss {q : ℝ} (hq : 0 < q) (a : ∀ x, 0 ≤ w x) (b : ∀ x, w x ≤ 1)
    (h : ∑ x, w x * P.p x = q) (B : Type) [Fintype B] [DecidableEq B] [Nonempty B] :
    selected P w q - q * log (Fintype.card B) ≤ loss P id B := by
  obtain ⟨g,e⟩ := loss_attained P id B
  rw [e,Function.comp_id,expand,expand,← sum_sub_distrib]
  let v := fun x => mass P g (g x)
  let c := q / Fintype.card B
  have hb : (0:ℝ) < Fintype.card B := by positivity
  have hc : 0 < c := div_pos hq hb
  have hv (x) : P.p x ≤ v x := Light.atom_le P.p g P.pos x
  have u (x : Ω) : w x * P.p x * (-log (P.p x)) + (w x * P.p x) * log c ≤
      (P.p x * -log (mass P id (id x)) - P.p x * -log (mass P g (g x))) +
      (c * (P.p x * (v x)⁻¹) - w x * P.p x) := by
    have h := log_le_sub_one_of_pos (div_pos hc (mass_here P g x))
    rw [log_div hc.ne' (mass_here P g x).ne',div_eq_mul_inv] at h
    change log c - log (v x) ≤ c * (v x)⁻¹ - 1 at h
    have p := P.pos x
    have l := mul_le_mul_of_nonneg_left h (mul_nonneg (a x) p.le)
    have k := mul_le_of_le_one_left
      (mul_nonneg p.le (sub_nonneg.mpr (log_le_log p (hv x)))) (b x)
    have r := mul_le_of_le_one_left (mul_nonneg hc.le (mul_nonneg p.le
      (inv_nonneg.mpr (p.le.trans (hv x))))) (b x)
    rw [id_eq,atom_mass]
    change _ ≤ (P.p x * -log (P.p x) - P.p x * -log (v x)) + _
    linarith only [l,k,r]
  have t := sum_le_sum (s:=univ) fun x _ => u x
  rw [sum_add_distrib,← sum_mul,h,sum_add_distrib,sum_sub_distrib
    (f:=fun x => c * (P.p x * (v x)⁻¹)),← mul_sum,h] at t
  have l : ∑ x, P.p x * (v x)⁻¹ ≤ (Fintype.card B:ℝ) :=
    Light.reciprocal_bound P.p g P.pos univ
  have z := mul_le_mul_of_nonneg_left l hc.le
  have eq : c * Fintype.card B = q := div_mul_cancel₀ _ hb.ne'
  rw [eq] at z
  have ec : log c = log q - log (Fintype.card B) := log_div hq.ne' hb.ne'
  rw [ec] at t
  unfold selected
  linarith only [t,z]

theorem fractional_selection_bound {q : ℝ} (hq : 0 < q) (a : ∀ x, 0 ≤ w x) (b : ∀ x, w x ≤ 1)
    (h : ∑ x, w x * P.p x = q) {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (f : Ω → B) :
    (∑ x, w x * P.p x * (-log (P.p x) - H P id)) +
      q * (H P id - log (Fintype.card B)) + q * log q ≤ cond P id f := by
  apply le_trans _ ((fractional_loss P w hq a b h B).trans (loss_le _ _ _))
  simp only [selected,mul_sub,sum_sub_distrib,← sum_mul,h]
  linarith

variable {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]

theorem arbitrary_allocation (Q : ∀ i, Source (X i)) (g : ∀ i, X i → ℝ)
    {q : ℝ} (hq : 0 < q) (a : ∀ i x, 0 ≤ g i x) (b : ∀ i x, g i x ≤ 1)
    (h : ∀ i, ∑ x, g i x * (Q i).p x = q) {B : ℕ} (hb : 1 ≤ B) :
    (∑ i, selected (Q i) (g i) q) - q * log B ≤ aggregate Q (fun _ => id) B := by
  apply le_aggregate _ _ hb
  intro d
  have e := sum_le_sum (s:=univ) fun i _ => fractional_loss (Q i) (g i) hq (a i) (b i) (h i) (Msg d i)
  rw [sum_sub_distrib,← mul_sum] at e
  apply le_trans _ e
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ hq.le
  have p : ∀ i, 0 < (d.size i:ℝ) := fun i => by exact_mod_cast d.pos i
  simp only [Msg,Fintype.card_fin]
  rw [← Real.log_prod univ (fun i => (d.size i:ℝ)) (fun i _ => (p i).ne')]
  apply log_le_log (prod_pos fun i _ => p i)
  exact_mod_cast d.fits

#print axioms fractional_selection_bound
#print axioms arbitrary_allocation
end DelayedInformation.Blocks

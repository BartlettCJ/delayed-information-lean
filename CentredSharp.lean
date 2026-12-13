import GaussianJet
import Spectrum

/-! Lemma 5. The estimate holds for every positive block length. -/
noncomputable section
open Real Finset
namespace DelayedInformation.Blocks
open Stein

variable {Ω : Type} [Fintype Ω] (P : Source Ω) (z : Ω → ℝ)

theorem normal_steps (zero : avg P z = 0) {σ B : ℝ} (hs : 0 < σ) (hb : 0 < B)
    (var : second P z = σ^2) (size : ∀ a, |z a| ≤ B) {n : ℕ} (hn : 1 ≤ n) :
    Steps P (fun a => z a / (σ*√(n:ℝ))) n ((n:ℝ)⁻¹) (B / (σ*√(n:ℝ))) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨?_,?_,mul_inv_cancel₀ hp.ne',?_,by positivity⟩
  · simp only [div_eq_mul_inv,avg_right,zero,zero_mul]
  · simp only [div_pow,mul_pow,sq_sqrt hp.le,div_eq_mul_inv,avg_right]
    unfold second at var
    rw [var]
    field_simp
    rw [mul_pow,sq_sqrt hp.le]
  · intro a
    rw [abs_div,abs_of_pos (by positivity : 0 < σ * √(n:ℝ))]
    exact div_le_div_of_nonneg_right (size a) (by positivity)

theorem sharp_walk (zero : avg P z = 0) {σ : ℝ} (hs : 0 < σ) (var : second P z = σ^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |plus (iid P n) (walk z univ) - σ * √((n:ℝ)/(2*π))| ≤ C / √(n:ℝ) := by
  let B := (∑ a, |z a|) + 1
  have hb : 0 < B := by unfold B; positivity
  have size (a : Ω) : |z a| ≤ B :=
    (single_le_sum (f:=fun a => |z a|) (fun _ _ => abs_nonneg _) (mem_univ a)).trans
      (le_add_of_nonneg_right zero_le_one)
  let μ := M 0 0
  have hp : 0 < μ := by unfold μ; rw [gaussian]; positivity
  have eq : 2*μ = √(2*π) := by
    unfold μ
    rw [gaussian, show π / (1/2) = 2*π by ring]
    ring
  have hA := scale_info.1
  refine ⟨21*(4*scaleM)*B^2/(2*μ*σ),by positivity,fun n hn => ?_⟩
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have u := sharp gaussianJet (normal_steps P z zero hs hb var size hn)
  let S : (Fin n → Ω) → ℝ := walk z univ
  let T := σ*√(n:ℝ)
  have ht : 0 < T := by unfold T; positivity
  have sm (x : Fin n → Ω) :
      |sumAt (fun a => z a / (σ*√(n:ℝ))) n x| = |S x| * T⁻¹ := by
    unfold sumAt S walk T
    rw [← sum_div,abs_div,abs_of_pos (by positivity : 0 < σ * √(n:ℝ)),div_eq_mul_inv]
  have mean : avg (iid P n) (fun x => |S x|) = 2 * plus (iid P n) S := by
    have a (x) : |S x| = 2*max (S x) 0 - S x := by
      rcases le_total (S x) 0 with h|h
      · rw [abs_of_nonpos h,max_eq_right h]; ring
      · rw [abs_of_nonneg h,max_eq_left h]; ring
    have b : avg (iid P n) S = 0 := (walk_moments P z zero _).1
    simp_rw [a]
    rw [avg_sub,avg_scale,b,sub_zero]
    rfl
  simp_rw [sm] at u
  rw [avg_right,mean] at u
  change |1 - μ * (2 * plus (iid P n) S * T⁻¹)| ≤ 21 * (4 * scaleM) * (B / T)^2 at u
  rw [sqrt_div pn.le,← eq,← mul_div_assoc]
  change |plus (iid P n) S - T / (2*μ)| ≤ _
  have id : plus (iid P n) S - T / (2*μ) =
      -(1 - μ * (2 * plus (iid P n) S * T⁻¹)) * (T/(2*μ)) := by field_simp; ring
  rw [id,abs_mul,abs_neg,abs_of_pos (show 0 < T/(2*μ) by positivity)]
  apply (mul_le_mul_of_nonneg_right u (show 0 ≤ T/(2*μ) by positivity)).trans_eq
  unfold T
  field_simp
  ring

theorem lemma5 {A : Type} [Fintype A] [DecidableEq A] (a : Ω → A) (h : 0 < variance P a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |centred P a n - √(variance P a) * √((n:ℝ)/(2*π))| ≤ C / √(n:ℝ) := by
  simp_rw [centred_eq]
  exact sharp_walk P (noise P a) (noise_zero P a) (sqrt_pos.mpr h) (sq_sqrt h.le).symm

#print axioms lemma5
end DelayedInformation.Blocks

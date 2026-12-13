import HalfChoice
import ExponentialWindow
import HeavyAtoms
import Fractional

/-! Finite estimates at the entropy threshold. A single error tolerance
controls the half selection, the strict tail and both collision terms. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks
open Stein

variable {Ω : Type} [Fintype Ω]
def fluct (P : Source Ω) (t : ℝ) (x : Ω) := -log (P.p x) - t

structure Central (P : Source Ω) (t v ε : ℝ) : Prop where
  positivePart : |plus P (fluct P t) - v| ≤ ε
  tailProb : |lightMass P t - 1/2| ≤ ε
  window : avg P (fun x => exp (-|fluct P t x|)) ≤ ε
  half : ∃ w : Ω → ℝ, (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≤ 1) ∧ (∑ x, w x * P.p x) = 1/2 ∧
      v - ε ≤ avg P (fun x => w x * fluct P t x)

theorem plus_div (P : Source Ω) (f : Ω → ℝ) {T : ℝ} (p : 0 < T) :
    plus P (fun x => f x / T) = plus P f / T := by
  unfold plus
  have e (x : Ω) : max (f x / T) 0 = max (f x) 0 * T⁻¹ := by
    rw [max_mul_of_nonneg _ _ (inv_nonneg.mpr p.le),zero_mul,div_eq_mul_inv]
  simp_rw [e]
  rw [avg_right,div_eq_mul_inv]

theorem strict_tail (P : Source Ω) (t : ℝ) {T : ℝ} (p : 0 < T) :
    avg P (fun x => side (-(fluct P t x / T))) = 1 - 2*lightMass P t := by
  have f (x) : side (-(fluct P t x / T)) =
      1-2*(if t < -log (P.p x) then 1 else 0) := by
    unfold side fluct
    split_ifs with h e e
    · have := div_pos (sub_pos.mpr e) p
      linarith
    · norm_num
    · norm_num
    · have := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt e)) p.le
      linarith
  simp_rw [f]
  rw [avg_sub,avg_const,avg_scale]
  simp only [lightMass,light,sum_filter,avg,mul_ite,mul_one,mul_zero]

variable [DecidableEq Ω] (P : Source Ω)

theorem fluct_iid (n : ℕ) (x : Fin n → Ω) :
    fluct (iid P n) (n*H P id) x = sumAt (noise P id) n x := by
  have a := repeat_center P id n x
  change surprise (iid P n) id x - _ = _ at a
  rw [surprise,id_eq,atom_mass] at a
  exact a

theorem central_iid (s : 0 < variance P id) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → C / √(n:ℝ) ≤ 1 →
      Central (iid P n) (n*H P id) (√(variance P id) * √((n:ℝ)/(2*π))) (C/√(n:ℝ)) := by
  let z := noise P id
  let σ := √(variance P id)
  have hs : 0 < σ := sqrt_pos.mpr s
  have var : second P z = σ^2 := (sq_sqrt s.le).symm
  let B := (∑ a, |z a|) + 1
  have hb : 0 < B := by unfold B; positivity
  have size (a : Ω) : |z a| ≤ B :=
    (single_le_sum (f:=fun a => |z a|) (fun _ _ => abs_nonneg _) (mem_univ a)).trans
      (le_add_of_nonneg_right zero_le_one)
  obtain ⟨K,hk,k⟩ := sharp_walk P z (noise_zero P id) hs var
  let A := 2000*L*B/σ
  let D := 720*L^2*B^2/σ
  let U := 4*(1+B)^3/σ
  let C := K+A+D+U
  have pl := localL.2.1
  have ha : 0 < A := by unfold A; positivity
  have hd : 0 < D := by unfold D; positivity
  have hu : 0 < U := by unfold U; positivity
  refine ⟨C,by unfold C; positivity,fun n hn small => ?_⟩
  let T := σ * √(n:ℝ)
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : 0 < T := by unfold T; positivity
  let S := sumAt z n
  let f := fun a => z a / T
  have st : Steps P f n ((n:ℝ)⁻¹) (B/T) := normal_steps P z (noise_zero P id) hs hb var size hn
  have sc (x : Fin n → Ω) : sumAt f n x = S x / T := by
    unfold f S sumAt walk
    rw [sum_div]
  have le {y : ℝ} (e : y ≤ C) : y/√(n:ℝ) ≤ C/√(n:ℝ) :=
    div_le_div_of_nonneg_right e (by positivity)
  have tiny : 2000*L*(B/T) ≤ C/√(n:ℝ) := by
    rw [show 2000*L*(B/T) = A/√(n:ℝ) by unfold T A; field_simp]
    exact le (by unfold C; linarith)
  have eq : fluct (iid P n) (n*H P id) = S := funext (fluct_iid P n)
  refine ⟨?_,?_,?_,?_⟩
  · rw [eq]
    exact (k n hn).trans (le (by unfold C; linarith))
  · have q := st.mirror.shift 0
    simp only [sub_zero,zero_mul,add_zero,reflect,sc] at q
    have u := strict_tail (iid P n) (n*H P id) ht
    rw [eq] at u
    rw [u] at q
    rw [abs_le] at q ⊢
    constructor <;> linarith only [q.1,q.2,tiny,div_pos hb ht, mul_pos pl (div_pos hb ht)]
  · simp only [eq]
    exact (exp_small P z (noise_zero P id) hs hb var size hn).trans (le (y:=U) (by unfold C; linarith))
  · obtain ⟨w,a,b,m,r⟩ := st.choose_half (tiny.trans small)
    refine ⟨w,a,b,m,?_⟩
    rw [show sumAt f n = fun x => S x / T from funext sc, plus_div _ _ ht] at r
    simp only [← mul_div_assoc] at r
    have e : avg (iid P n) (fun x => w x * S x / T) =
        avg (iid P n) (fun x => w x * S x) / T := by simp only [div_eq_mul_inv,avg_right]
    rw [e] at r
    have y := mul_le_mul_of_nonneg_right r ht.le
    rw [sub_mul,div_mul_cancel₀ _ ht.ne',div_mul_cancel₀ _ ht.ne',
      show 720*L^2*(B/T)^2*T = D/√(n:ℝ) by unfold D T; field_simp; ring] at y
    have h1 : (K+D) / √(n:ℝ) ≤ C / √(n:ℝ) := le (by unfold C; linarith)
    rw [add_div] at h1
    have h2 := (abs_le.mp (k n hn)).1
    rw [eq]
    unfold S sumAt at *
    unfold σ at *
    linarith only [y,h1,h2]

#print axioms central_iid
end DelayedInformation.Blocks

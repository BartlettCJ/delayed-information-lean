import MomentsIID

/-! Nonasymptotic positive-part bounds independent of limit theorems. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks
variable {Ω : Type} [Fintype Ω] (P : Source Ω)

def plus (g : Ω → ℝ) := avg P (fun x => max (g x) 0)
def second (g : Ω → ℝ) := avg P (fun x => g x ^ 2)
def fourth (g : Ω → ℝ) := avg P (fun x => g x ^ 4)

theorem avg_nn {g : Ω → ℝ} (h : ∀ x, 0 ≤ g x) : 0 ≤ avg P g :=
  sum_nonneg fun x _ => mul_nonneg (P.pos x).le (h x)

theorem second_nn (g : Ω → ℝ) : 0 ≤ second P g := avg_nn P fun _ => sq_nonneg _

theorem truncation {x T : ℝ} (h : 1 ≤ T) :
    T * x^2 ≤ T^2 * (2 * max x 0 - x) + x^4 := by
  have p : 0 < T := by linarith
  have a : 2 * max x 0 - x = |x| := by
    rcases le_total x 0 with e|e
    · rw [max_eq_right e,abs_of_nonpos e]; ring
    · rw [max_eq_left e,abs_of_nonneg e]; ring
  rw [a]
  rcases le_total |x| T with u|u
  · have d := mul_le_mul_of_nonneg_right u (abs_nonneg x)
    rw [← sq,sq_abs] at d
    have e := mul_le_mul_of_nonneg_left d p.le
    linarith only [e,show 0 ≤ x^4 by positivity]
  · have d := mul_le_mul_of_nonneg_left (h.trans u) (abs_nonneg x)
    rw [← sq,sq_abs,mul_one] at d
    have e := mul_le_mul_of_nonneg_right (u.trans d) (sq_nonneg x)
    linarith only [e,show 0 ≤ T^2 * |x| by positivity]

theorem fluctuation {g : Ω → ℝ} (zero : avg P g = 0) {v c : ℝ}
    (v2 : second P g = v) (v4 : fourth P g ≤ c) (hv : 0 < v) (hc : 0 ≤ c) :
    v / (2 * (1+c/v)^2) ≤ plus P g ∧ plus P g ≤ v+1 := by
  let T := 1+c/v
  have hT : 1 ≤ T := le_add_of_nonneg_right (div_nonneg hc hv.le)
  have t := avg_le P (fun x => truncation (x := g x) hT)
  unfold plus
  unfold second at v2
  unfold fourth at v4
  simp only [avg_scale,avg_add,avg_sub,zero,sub_zero,v2] at t
  constructor
  · have eq : T*v = v+c := by rw [show T = 1+c/v from rfl,add_mul,one_mul,div_mul_cancel₀ _ hv.ne']
    have p : 0 < T := by linarith
    rw [div_le_iff₀ (show 0 < 2*T^2 by positivity)]
    linarith only [t,v4,eq]
  · have le (x) : max (g x) 0 ≤ g x ^ 2 + 1 :=
      max_le (by nlinarith [sq_nonneg (g x-1)]) (by positivity)
    exact (avg_le P le).trans_eq (by rw [avg_add,avg_const,v2])

variable (z : Ω → ℝ)
def normalized (n : ℕ) (x : Fin n → Ω) := (√(n:ℝ))⁻¹ * walk z univ x
def bound4 := fourth P z + 3*(second P z)^2

theorem normalized_moments (zero : avg P z = 0) {n : ℕ} (hn : 1 ≤ n) :
    avg (iid P n) (normalized z n) = 0 ∧
    second (iid P n) (normalized z n) = second P z ∧
    fourth (iid P n) (normalized z n) ≤ bound4 P z := by
  have h := walk_moments P z zero (univ : Finset (Fin n))
  simp only [card_univ,Fintype.card_fin] at h
  have s : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have u : 0 ≤ fourth P z := avg_nn P fun _ => by positivity
  have e : (√(n:ℝ))⁻¹ ^ 2 = (n:ℝ)⁻¹ := by rw [inv_pow,sq_sqrt s.le]
  have e' : (√(n:ℝ))⁻¹ ^ 4 = ((n:ℝ)^2)⁻¹ := by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,e,inv_pow]
  unfold second fourth bound4 normalized
  simp only [mul_pow,avg_scale,h.1,h.2.1,h.2.2,mul_zero,e,e',inv_mul_cancel_left₀ s.ne',true_and]
  rw [inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ)^2)]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have d := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith) u
  have b := mul_nonneg s.le (sq_nonneg (second P z))
  unfold fourth second at *
  linarith only [d,b]

theorem positive_order (zero : avg P z = 0) (hv : 0 < second P z) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * √(n:ℝ) ≤ plus (iid P n) (walk z univ) ∧
      plus (iid P n) (walk z univ) ≤ (second P z + 1) * √(n:ℝ) := by
  have hb : 0 ≤ bound4 P z := add_nonneg (avg_nn P fun _ => by positivity) (by positivity)
  refine ⟨second P z / (2*(1+bound4 P z / second P z)^2),by positivity,?_⟩
  intro n hn
  have h := normalized_moments P z zero hn
  have u := fluctuation (iid P n) h.1 h.2.1 h.2.2 hv hb
  have p : 0 < √(n:ℝ) := sqrt_pos_of_pos (by exact_mod_cast (show 0 < n from hn))
  have eq : plus (iid P n) (normalized z n) * √(n:ℝ) = plus (iid P n) (walk z univ) := by
    have a (x : Fin n → Ω) : max (normalized z n x) 0 =
        (√(n:ℝ))⁻¹ * max (walk z univ x) 0 := by
      rw [mul_max_of_nonneg _ _ (inv_pos.mpr p).le,mul_zero]
      rfl
    unfold plus
    simp_rw [a]
    rw [avg_scale,mul_comm,mul_inv_cancel_left₀ p.ne']
  rw [← eq]
  exact ⟨mul_le_mul_of_nonneg_right u.1 p.le,mul_le_mul_of_nonneg_right u.2 p.le⟩

#print axioms positive_order
end DelayedInformation.Blocks

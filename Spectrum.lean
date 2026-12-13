import TailBounds
import Fluctuation

/-! The spectrum of a deterministic iid label. Labels may have
unused letters. Flatness is tested on the supported values. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
variable (P : Source Ω) (a : Ω → A)

def noise (x : Ω) := surprise P a x - H P a
def variance := second P (noise P a)
def repeatMap (n : ℕ) (x : Fin n → Ω) (k : Fin n) := a (x k)
def centred (n : ℕ) := tail (iid P n) (repeatMap a n) (n * H P a)
def flatLabel := ∀ x z, mass P a (a x) = mass P a (a z)

theorem noise_zero : avg P (noise P a) = 0 := by
  unfold noise
  rw [avg_sub,avg_const]
  exact sub_eq_zero.mpr (expand P a).symm

theorem H_nn : 0 ≤ H P a := by
  rw [← cond_const P a ()]
  exact cond_nn _ _ _

theorem flat_iff : variance P a = 0 ↔ flatLabel P a := by
  have hp : ∀ x, 0 ≤ P.p x * noise P a x ^ 2 :=
    fun x => mul_nonneg (P.pos x).le (sq_nonneg _)
  constructor
  · intro e
    have hh (x : Ω) : surprise P a x = H P a := by
      have u := (sum_eq_zero_iff_of_nonneg (fun x _ => hp x)).mp e x (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp u).resolve_left (P.pos x).ne'))
    intro x z
    have h := (hh x).trans (hh z).symm
    exact Real.log_injOn_pos (mass_here P a x) (mass_here P a z) (neg_injective h)
  · intro h
    have hh (x : Ω) : noise P a x = 0 := by
      have r : surprise P a = fun _ => surprise P a x :=
        funext fun z => by simp only [surprise,h z x]
      have u : H P a = avg P (surprise P a) := expand P a
      rw [r,avg_const] at u
      exact sub_eq_zero.mpr u.symm
    unfold variance second avg
    simp [hh]

theorem repeat_entropy (n : ℕ) : H (iid P n) (repeatMap a n) = n * H P a := by
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    collect_H (fun _ : Fin n => P) (fun _ => a)

omit [Fintype A] in
theorem repeat_mass (n : ℕ) (y : Fin n → A) :
    mass (iid P n) (repeatMap a n) y = ∏ k, mass P a (y k) := by
  simp only [mass,cell,sum_filter,iid,independent]
  rw [Fintype.prod_sum (fun k x => if a x = y k then P.p x else 0)]
  apply sum_congr rfl
  intro x _
  simp only [prod_ite_zero,mem_univ,forall_true_left,repeatMap,funext_iff]

theorem repeat_center (n : ℕ) (x : Fin n → Ω) :
    surprise (iid P n) (repeatMap a n) x - n * H P a =
      walk (noise P a) univ x := by
  rw [surprise,repeat_mass]
  simp only [repeatMap]
  rw [Real.log_prod _ _ (fun k _ => (mass_here P a (x k)).ne')]
  simp [walk,noise,surprise,repeatMap,sum_sub_distrib,sum_neg_distrib]

theorem centred_eq (n : ℕ) :
    centred P a n = plus (iid P n) (walk (noise P a) univ) := by
  simp only [centred,tail,repeat_center,plus,avg]

theorem centred_flat (h : flatLabel P a) (n : ℕ) : centred P a n = 0 := by
  have e := (flat_iff P a).mpr h
  have r (x : Ω) : noise P a x = 0 := by
    have u := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun x _ =>
      mul_nonneg (P.pos x).le (sq_nonneg (noise P a x)))).mp e x (mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp u).resolve_left (P.pos x).ne')
  rw [centred_eq]
  simp [walk,r,plus,avg]

theorem centred_order (h : ¬flatLabel P a) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * √(n:ℝ) ≤ centred P a n ∧ centred P a n ≤ (variance P a+1) * √(n:ℝ) := by
  have hv := (second_nn P (noise P a)).lt_of_ne' (mt (flat_iff P a).mp h)
  simp_rw [centred_eq]
  exact positive_order P (noise P a) (noise_zero P a) hv

theorem centred_upper (n : ℕ) (hn : 1 ≤ n) :
    centred P a n ≤ (variance P a + 1) * √(n:ℝ) := by
  by_cases h : flatLabel P a
  · rw [centred_flat P a h,(flat_iff P a).mpr h]
    positivity
  obtain ⟨_,_,e⟩ := centred_order P a h
  exact (e n hn).2

#print axioms centred_order
end DelayedInformation.Blocks

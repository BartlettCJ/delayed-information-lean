import Shifted
import SelectTail

/-! The optimal half of a finite sum can be chosen with a loss of
order h squared in normalised units, allowing a split boundary atom. -/
noncomputable section
open Finset Real MeasureTheory
namespace DelayedInformation.Blocks.Stein

variable {Ω : Type} [Fintype Ω] {P : Source Ω} {z : Ω → ℝ} {n : ℕ} {v h : ℝ}

theorem Steps.mirror (s : Steps P z n v h) : Steps P (fun a => -z a) n v h := by
  have u := s.zero
  unfold avg at u
  refine ⟨by simp only [avg,mul_neg,sum_neg_distrib,u,neg_zero],?_,s.norm,?_,s.pos⟩
  · simpa only [neg_sq] using s.var
  · simpa only [abs_neg] using s.size

omit [Fintype Ω] in
theorem reflect (x : Fin n → Ω) :
    sumAt (fun a => -z a) n x = -sumAt z n x := by simp [sumAt,walk]

theorem mills_lower : 6/5 ≤ M 0 0 := by
  have i (j) := weight_ok j (le_refl (0:ℝ))
  have a := (i 3).const_mul (4:ℝ)
  have b := (i 2).const_mul (6:ℝ)
  have c := (i 1).const_mul (4:ℝ)
  have p : 0 ≤ ∫ t in Set.Ioi (0:ℝ), weight 4 0 t - 4*weight 3 0 t +
      6*weight 2 0 t - 4*weight 1 0 t + weight 0 0 t := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t _
    unfold weight
    convert mul_nonneg (show 0 ≤ (t-1)^4 by positivity)
      (exp_pos (-(1/2:ℝ)*t^2 - 0*t)).le using 1; ring
  erw [integral_add ((((i 4).sub a).add b).sub c) (i 0),integral_sub (((i 4).sub a).add b) c,
    integral_add ((i 4).sub a) b,integral_sub (i 4) a,integral_const_mul,integral_const_mul,
    integral_const_mul] at p
  have u := m_rec 1 (le_refl (0:ℝ))
  have v := m_rec 2 (le_refl (0:ℝ))
  have w := m_rec 3 (le_refl (0:ℝ))
  have q := localL.1
  norm_num at u v w
  unfold M at u v w q ⊢
  linarith only [u,v,w,q,p]

theorem Steps.upper_median (s : Steps P z n v h) (small : 2000*L*h ≤ 1)
    (w : (Fin n → Ω) → ℝ) (a : ∀ x, w x ≤ 1) (b : avg (iid P n) w = 1/2)
    {t : ℝ} (e : ∀ x, sumAt z n x < t → w x = 0) : t ≤ 120*L*h := by
  have pl := localL.2.1
  have ph := s.pos
  by_cases ht : t ≤ 0
  · exact ht.trans (by positivity)
  let c := min t (1/10)
  have u : 0 ≤ c := le_min (by linarith) (by norm_num)
  have v1 : c ≤ 1/10 := min_le_right _ _
  have l := avg_le (iid P n) (f:=fun x => 2*w x-1)
    (g:=fun x => side (sumAt z n x - c)) (fun x => by
      simp only [side]
      split
      · linarith [a x]
      · rw [e x (by have : c ≤ t := min_le_left _ _; linarith)]
        norm_num)
  rw [avg_sub,avg_scale,b,avg_const] at l
  have var1 : second (iid P n) (sumAt z n) = 1 := by
    have m := (walk_moments P z s.zero (univ : Finset (Fin n))).2.1
    rw [card_univ,Fintype.card_fin,s.var,s.norm] at m
    exact m
  have m := mean_abs (iid P n) (sumAt z n)
  rw [var1,sqrt_one] at m
  have ga := mills_lower
  have low (y : ℝ) : 6/5 - |y| - c ≤ tailFn (y-c) := by
    have k := lipschitz_m 0 0 (y-c)
    rw [abs_zero,sub_zero,localL.1,mul_one] at k
    have q := abs_sub y c
    rw [abs_of_nonneg u] at q
    unfold tailFn
    linarith only [ga,(abs_le.mp k).1,q]
  have q := avg_le (iid P n) fun x => low (sumAt z n x)
  rw [avg_sub,avg_sub,avg_const,avg_const] at q
  have p : 1/10 ≤ avg (iid P n) (fun x => tailFn (sumAt z n x - c)) := by linarith
  have k : c ≤ 120*L*h := by
    linarith only [mul_le_mul_of_nonneg_left p u,l,(abs_le.mp (s.shift c)).2]
  rcases le_total t (1/10) with f|f
  · rwa [show c = t from min_eq_left f] at k
  · rw [show c = 1/10 from min_eq_right f] at k
    linarith only [k,small]

theorem Steps.choose_half (s : Steps P z n v h) (small : 2000*L*h ≤ 1) :
    ∃ w : (Fin n → Ω) → ℝ, (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≤ 1) ∧
      (∑ x, w x * (iid P n).p x) = 1/2 ∧
      plus (iid P n) (sumAt z n) - 720*L^2*h^2 ≤
        avg (iid P n) (fun x => w x * sumAt z n x) := by
  obtain ⟨t,w,a,b,l,u,hw⟩ := select_tail (iid P n) (sumAt z n)
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  refine ⟨w,a,b,hw,?_⟩
  have m : avg (iid P n) w = 1/2 := by
    unfold avg
    simp_rw [mul_comm ((iid P n).p _)]
    exact hw
  have t1 := s.upper_median small w b m u
  have t2 := s.mirror.upper_median small (fun x => 1-w x) (fun x => sub_le_self _ (a x))
    (by rw [avg_sub,avg_const,m]; norm_num) (t:=-t)
    (fun x e => by rw [reflect] at e; dsimp only; rw [l x (by linarith),sub_self])
  have step (x : Fin n → Ω) :
      max (sumAt z n x) 0 - w x*sumAt z n x ≤
        t*((side (sumAt z n x)+1)/2 - w x) := by
    let y := sumAt z n x
    have j : 0 ≤ w x*(y-t) ∨ w x = 0 := by
      rcases lt_or_ge y t with h|h
      · exact Or.inr (u x h)
      exact Or.inl (mul_nonneg (a x) (sub_nonneg.mpr h))
    have k : (1-w x)*(y-t) ≤ 0 ∨ w x = 1 := by
      rcases lt_or_ge t y with h|h
      · exact Or.inr (l x h)
      exact Or.inl (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (b x)) (sub_nonpos.mpr h))
    change max y 0 - w x*y ≤ t*((side y+1)/2 - w x)
    unfold side
    split
    · next h =>
        rw [max_eq_left h]
        rcases k with p|p
        · linarith only [p]
        · rw [p]; norm_num
    · next h =>
        rw [max_eq_right (le_of_not_ge h)]
        rcases j with p|p
        · linarith only [p]
        · rw [p]; norm_num
  have r := avg_le (iid P n) step
  simp only [div_eq_mul_inv,avg_sub,avg_scale,avg_right,avg_add,avg_const,m] at r
  have f := s.shift 0
  simp only [sub_zero,zero_mul,add_zero] at f
  have y := mul_le_mul (abs_le.mpr ⟨by linarith only [t2],t1⟩) f (abs_nonneg _)
    (show 0 ≤ 120*L*h from by have := localL.2.1; have := s.pos; positivity)
  rw [← abs_mul] at y
  unfold plus
  linarith only [r,(abs_le.mp y).2]

#print axioms Steps.choose_half
end DelayedInformation.Blocks.Stein

import Dispersion

/-! A finite leave-one-out identity and a uniform concentration bound.
The step has variance v and absolute size at most h. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks.Stein

def near (h t : ℝ) := if |t| ≤ h then (1:ℝ) else 0

variable {Ω : Type} [Fintype Ω] (P : Source Ω) (z : Ω → ℝ) {n : ℕ}

def sumAt (n : ℕ) (x : Fin n → Ω) := walk z univ x
def omitAt (i : Fin n) (x : Fin n → Ω) := walk z (univ.erase i) x

omit [Fintype Ω] in
theorem restore (i : Fin n) (x : Fin n → Ω) :
    omitAt z i x + z (x i) = sumAt z n x :=
  sum_erase_add univ (fun j => z (x j)) (mem_univ i)

omit [Fintype Ω] in
theorem fixed (i : Fin n) (x : Fin n → Ω) (a : Ω) :
    omitAt z i (Function.update x i a) = omitAt z i x := by
  unfold omitAt walk
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem refresh (i : Fin n) (G : ℝ → ℝ → ℝ) :
    avg (iid P n) (fun x => avg P (fun a => G (omitAt z i x) (z a))) =
      avg (iid P n) (fun x => G (omitAt z i x) (z (x i))) := by
  have e := fresh (fun _ : Fin n => P) i (fun x => G (omitAt z i x) (z (x i)))
  simp only [fixed,Function.update_self] at e
  exact e

def test (v : ℝ) (f g : ℝ → ℝ) (t d : ℝ) := d * f (t+d) - v * g (t+d)

theorem stein_sum (v : ℝ) (norm : n*v = 1) (f g : ℝ → ℝ) :
    (∑ i : Fin n, avg (iid P n) (fun x => avg P (fun a =>
      test v f g (omitAt z i x) (z a)))) =
    avg (iid P n) (fun x => sumAt z n x * f (sumAt z n x) - g (sumAt z n x)) := by
  simp_rw [refresh P z _ (test v f g),test,restore]
  unfold avg
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum,sum_sub_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_assoc,norm,one_mul]
  rfl

def ramp (h c t : ℝ) := max (-(2*h)) (min (2*h) (t-c))

theorem ramp_step {h t d : ℝ} (hd : |d| ≤ h) (c : ℝ) :
    d^2 * near h (t-c) ≤ d * (ramp h c (t+d) - ramp h c t) := by
  unfold near ramp
  split_ifs with he
  · obtain ⟨a,b⟩ := abs_le.mp he
    obtain ⟨u,w⟩ := abs_le.mp hd
    rw [min_eq_right (by linarith),min_eq_right (by linarith),
      max_eq_right (by linarith),max_eq_right (by linarith)]
    exact le_of_eq (by ring)
  rw [mul_zero]
  rcases le_total 0 d with a|a
  · exact mul_nonneg a (sub_nonneg.mpr (max_le_max le_rfl (min_le_min le_rfl (by linarith))))
  · exact mul_nonneg_of_nonpos_of_nonpos a
      (sub_nonpos.mpr (max_le_max le_rfl (min_le_min le_rfl (by linarith))))

theorem ramp_cap {h : ℝ} (hh : 0 ≤ h) (c t : ℝ) :
    t * ramp h c t ≤ 2*h*|t| := by
  have r : |ramp h c t| ≤ 2*h :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  apply (le_abs_self _).trans
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right r (abs_nonneg _)

theorem avg_right (c : ℝ) (f : Ω → ℝ) : avg P (fun x => f x * c) = avg P f * c := by
  simp only [avg,mul_assoc,sum_mul]

structure Steps (P : Source Ω) (z : Ω → ℝ) (n : ℕ) (v h : ℝ) : Prop where
  zero : avg P z = 0
  var : avg P (fun a => z a ^ 2) = v
  norm : n*v = 1
  size : ∀ a, |z a| ≤ h
  pos : 0 < h

variable {P z} {v h : ℝ}

theorem Steps.strip (s : Steps P z n v h) (c : ℝ) :
    (∑ i : Fin n, avg (iid P n) (fun x => v * near h (omitAt z i x - c))) ≤ 2*h := by
  have local_bound (t : ℝ) :
      v * near h (t-c) ≤ avg P (fun a => test v (ramp h c) (fun _ => 0) t (z a)) := by
    have a := avg_le P (fun a => ramp_step (t:=t) (s.size a) c)
    simp only [mul_sub,avg_sub,avg_right,s.var,s.zero,zero_mul,sub_zero] at a
    simpa only [test,mul_zero,sub_zero] using a
  have a := sum_le_sum (s:=univ) (fun (i : Fin n) _ =>
    avg_le (iid P n) (fun x => local_bound (omitAt z i x)))
  rw [stein_sum P z v s.norm] at a
  simp only [sub_zero] at a
  have w : second (iid P n) (sumAt z n) = 1 := by
    have u := (walk_moments P z s.zero (univ : Finset (Fin n))).2.1
    rw [card_univ,Fintype.card_fin,s.var,s.norm] at u
    exact u
  have q := mean_abs (iid P n) (sumAt z n)
  rw [w,sqrt_one] at q
  refine a.trans ((avg_le _ (fun x => ramp_cap s.pos.le c (sumAt z n x))).trans ?_)
  rw [avg_scale]
  exact mul_le_of_le_one_right (by have := s.pos; positivity) q

#print axioms Steps.strip
end DelayedInformation.Blocks.Stein

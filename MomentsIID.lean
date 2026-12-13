import Slices

/-! Moments of a centred information sum, obtained by resampling a single
coordinate. The fourth moment supplies a lower bound without a CLT. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω : Type} [Fintype Ω] (P : Source Ω)
def avg (g : Ω → ℝ) := ∑ x, P.p x * g x

theorem avg_add (f g : Ω → ℝ) :
    avg P (fun x => f x + g x) = avg P f + avg P g := by
  simp only [avg,mul_add,sum_add_distrib]
theorem avg_sub (f g : Ω → ℝ) :
    avg P (fun x => f x - g x) = avg P f - avg P g := by
  simp only [avg,mul_sub,sum_sub_distrib]
theorem avg_scale (c : ℝ) (f : Ω → ℝ) :
    avg P (fun x => c * f x) = c * avg P f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _
theorem avg_const (c : ℝ) : avg P (fun _ => c) = c := by
  simp [avg,← sum_mul,P.total]
theorem avg_le {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : avg P f ≤ avg P g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.pos x).le

variable {n : ℕ}
def iid (n : ℕ) := independent (fun _ : Fin n => P)

def walk (z : Ω → ℝ) (s : Finset (Fin n)) (x : Fin n → Ω) := ∑ j ∈ s, z (x j)

theorem resample (i : Fin n) (g : Ω → ℝ) (f : (Fin n → Ω) → ℝ)
    (h : ∀ x v, f (Function.update x i v) = f x) :
    avg (iid P n) (fun x => g (x i) * f x) = avg P g * avg (iid P n) f := by
  have e := fresh (fun _ : Fin n => P) i (fun x => g (x i) * f x)
  simp only [h,Function.update_self,← mul_assoc,← sum_mul] at e
  unfold iid avg
  simp only [← mul_assoc]
  rw [← e, mul_sum (s := univ (α := Fin n → Ω))]
  exact sum_congr rfl (fun x _ => by ring)

theorem coordinate (i : Fin n) (g : Ω → ℝ) :
    avg (iid P n) (fun x => g (x i)) = avg P g := by
  simpa only [avg_const, mul_one] using resample P i g (fun _ => 1) (fun _ _ => rfl)

variable (z : Ω → ℝ)

theorem mixed (i : Fin n) {s : Finset (Fin n)} (hi : i ∉ s) (r k : ℕ) :
    avg (iid P n) (fun x => z (x i)^r * walk z s x ^ k) =
      avg P (fun v => z v ^ r) * avg (iid P n) (fun x => walk z s x ^ k) := by
  apply resample P i (fun v => z v ^ r)
  intro x v
  unfold walk
  congr 1
  exact sum_congr rfl (fun j hj => by rw [Function.update_of_ne (show j ≠ i from
    fun h => hi (h ▸ hj))])

theorem walk_moments (zero : avg P z = 0) (s : Finset (Fin n)) :
    let Q := iid P n
    let v := avg P (fun x => z x ^ 2)
    let u := avg P (fun x => z x ^ 4)
    avg Q (walk z s) = 0 ∧
    avg Q (fun x => walk z s x ^ 2) = s.card * v ∧
    avg Q (fun x => walk z s x ^ 4) =
      s.card * u + 3 * s.card * ((s.card:ℝ)-1) * v^2 := by
  dsimp only
  induction s using Finset.induction_on with
  | empty => simp [walk,avg]
  | @insert i s hi ih =>
    obtain ⟨a,b,c⟩ := ih
    have m1 := mixed P z i hi 1 1
    have m2 := mixed P z i hi 2 2
    have m3 := mixed P z i hi 1 3
    have m4 := mixed P z i hi 3 1
    simp only [pow_one,zero,a,zero_mul,mul_zero,b] at m1 m2 m3 m4
    have w : walk z (insert i s) = fun x => z (x i) + walk z s x :=
      funext fun x => sum_insert hi
    have v (x : Fin n → Ω) : (z (x i) + walk z s x) ^ 2 =
        z (x i)^2 + 2 * (z (x i) * walk z s x) + walk z s x ^ 2 := by ring
    have u (x : Fin n → Ω) : (z (x i) + walk z s x) ^ 4 =
        z (x i)^4 + 4 * (z (x i)^3 * walk z s x) +
        6 * (z (x i)^2 * walk z s x ^ 2) + 4 * (z (x i) * walk z s x ^ 3) +
        walk z s x ^ 4 := by ring
    rw [w, card_insert_of_not_mem hi, Nat.cast_add,Nat.cast_one]
    simp only [v,u,avg_add,avg_scale,coordinate P i z,zero,a,b,c,m1,m2,m3,m4,
      coordinate P i (fun x => z x ^ 2),coordinate P i (fun x => z x ^ 4)]
    constructor
    · ring
    constructor <;> ring

#print axioms walk_moments
end DelayedInformation.Blocks

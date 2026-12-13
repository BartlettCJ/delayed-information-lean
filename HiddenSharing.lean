import HiddenCode

/-! Two designs suffice even with hidden observation noise. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
variable {X : ι → Type} [∀ i, Fintype (X i)]
variable (P : ∀ i, Source (X i)) (f : (∀ i, X i) → Y) (R : Access X)

theorem hidden_combine {p q : Point} {t r v : ℝ}
    (a : HiddenAch P f R p) (b : HiddenAch P f R q) (hn : 0 ≤ q.1) (order : q.1 ≤ p.1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hr : t*p.1+(1-t)*q.1 ≤ r) (hv : v ≤ t*p.2+(1-t)*q.2) :
    HiddenAch P f R (r,v) := by
  obtain ⟨C,hc,u⟩ := a
  obtain ⟨D,hd,w⟩ := b
  refine ⟨C+D+|p.2-q.2|,by positivity,fun n => ?_⟩
  by_cases hz : n = 0
  · subst n
    simpa using earn_zero P f R 0 _ (states_pos ((0:ℝ)*r))
  have h : 1 ≤ n := by omega
  let k := ⌊(n:ℝ)*t⌋₊
  have e : (k:ℝ) ≤ n*t := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ht.1)
  have z : k ≤ n := by exact_mod_cast e.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) ht.2)
  let l := n-k
  have s : k+l = n := Nat.add_sub_of_le z
  have eq : (l:ℝ) = n - (k:ℝ) := Nat.cast_sub z
  have budget : states (k*p.1) * states (l*q.1) ≤ states (n*r) := by
    apply states_mul (mul_nonneg (Nat.cast_nonneg k) (hn.trans order)) (mul_nonneg (Nat.cast_nonneg l) hn)
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n),
      mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr order)]
  have j := Earn.concat (u k) (w l) budget
  rw [s] at j
  have f1 : √(k:ℝ) ≤ √(n:ℝ) := sqrt_le_sqrt (by exact_mod_cast z)
  have f2 : √(l:ℝ) ≤ √(n:ℝ) := sqrt_le_sqrt (by exact_mod_cast show l ≤ n from Nat.sub_le _ _)
  have d : (n*t-k)*(p.2-q.2) ≤ |p.2-q.2| * √(n:ℝ) := by
    rw [mul_comm]
    have le : (n:ℝ)*t - k ≤ 1 := by
      have q : (n:ℝ)*t < (k:ℝ)+1 := Nat.lt_floor_add_one _
      linarith only [q]
    exact mul_le_mul (le_abs_self _) (le.trans (one_le_sqrt.mpr (by exact_mod_cast h)))
      (sub_nonneg.mpr e) (abs_nonneg _)
  apply j.weaken
  change n*v - _ ≤ _
  rw [eq]
  rw [eq] at f2
  linarith only [d,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left f1 hc,mul_le_mul_of_nonneg_left f2 hd]

theorem hidden_best {A : Set Point} (compact : IsCompact A) (zero : (0,0) ∈ A)
    (points : ∀ p ∈ A, 0 ≤ p.1 ∧ HiddenAch P f R p) {r : ℝ} (hr : 0 < r) :
    HiddenAch P f R (r,best A r) := by
  obtain ⟨p,hp,q,hq,t,ht,u,v⟩ := two_points hr zero compact
  obtain ⟨a,b⟩ := points p hp
  obtain ⟨c,d⟩ := points q hq
  rcases le_total q.1 p.1 with e|e
  · exact hidden_combine P f R b d c e ht u v
  · exact hidden_combine P f R d b a e (t:=1-t)
      ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩ (by linarith only [u]) (by linarith only [v])

variable [∀ i, DecidableEq (X i)]

theorem noisy_lower {r : ℝ} (hr : 0 ≤ r) :
    HiddenAch P f R (r,best (allowed P f R) r) := by
  classical
  rcases hr.eq_or_lt with e|e
  · have h := best_le (allowed_zero P f R) (allowed_sides P f R) hr
    have u := (h.trans (min_le_left _ _)).trans e.ge
    refine ⟨0,le_rfl,fun n => ?_⟩
    apply (earn_zero P f R n _ (states_pos _)).weaken
    rw [zero_mul,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) u
  apply hidden_best P f R (blind_compact f R P) (allowed_zero P f R) _ e
  rintro _ ⟨V,inst,K,hk,bl,rfl⟩
  unfold pt
  rw [rate_product P K hk]
  refine ⟨sum_nonneg fun i _ => ?_,hidden_point P f R K hk bl⟩
  obtain ⟨_,_,_,_,_,_,w⟩ := lemma2 (P i) (K i) (hk i)
  exact w.nonneg

#print axioms noisy_lower
end DelayedInformation.Blocks

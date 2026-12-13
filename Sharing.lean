import Concatenate
import KernelPoint
import TwoPoints

/-! Round toward the cheaper of two optimising points. No unused
positions or external random time share are needed. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

theorem states_mul {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ c) :
    states a * states b ≤ states c := by
  unfold states
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.le_floor
  rw [Nat.cast_add]
  apply le_trans _ (div_le_div_of_nonneg_right h log2_pos.le)
  rw [add_div]
  exact add_le_add (Nat.floor_le (div_nonneg ha log2_pos.le)) (Nat.floor_le (div_nonneg hb log2_pos.le))

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
    {X : ι → Type} [∀ i, Fintype (X i)] (P : ∀ i, Source (X i)) (f : (∀ i, X i) → Y)

theorem V_nonneg (n B : ℕ) (hb : 1 ≤ B) : 0 ≤ V P f n B := by
  let d := emptyAlloc ι hb
  exact (sub_nonneg.mpr (cond_le _ _ _)).trans
    (feasible_le (blocks P n) (observe n f) d (fun _ _ => ⟨0,Nat.one_pos⟩))

theorem all_lengths {p : Point} (h : Achieves P f p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n*p.2-C*√(n:ℝ) ≤ V P f n (states (n*p.1)) := by
  obtain ⟨C,hc,t⟩ := h
  refine ⟨C,hc,fun n => ?_⟩
  by_cases z : n = 0
  · subst n
    simpa using V_nonneg P f 0 _ (states_pos ((0:ℝ)*p.1))
  exact t n (by omega)

theorem combine_ordered {p q : Point} {t r v : ℝ}
    (a : Achieves P f p) (b : Achieves P f q) (hn : 0 ≤ q.1) (order : q.1 ≤ p.1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hr : t*p.1+(1-t)*q.1 ≤ r) (hv : v ≤ t*p.2+(1-t)*q.2) :
    Achieves P f (r,v) := by
  obtain ⟨C,hc,u⟩ := all_lengths P f a
  obtain ⟨D,hd,w⟩ := all_lengths P f b
  refine ⟨C+D+|p.2-q.2|,by positivity,fun n h => ?_⟩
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
  have j := (add_le_add (u k) (w l)).trans (concat P f _ _ _ (states_pos _) (states_pos _) budget)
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
  change n*v - _ ≤ V P f n (states (n*r))
  apply le_trans _ j
  rw [eq]
  rw [eq] at f2
  linarith only [d,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left f1 hc,mul_le_mul_of_nonneg_left f2 hd]

theorem achieve_best {A : Set Point} (compact : IsCompact A) (zero : (0,0) ∈ A)
    (points : ∀ p ∈ A, 0 ≤ p.1 ∧ Achieves P f p) {r : ℝ} (hr : 0 < r) :
    Achieves P f (r,best A r) := by
  obtain ⟨p,hp,q,hq,t,ht,u,v⟩ := two_points hr zero compact
  obtain ⟨a,b⟩ := points p hp
  obtain ⟨c,d⟩ := points q hq
  rcases le_total q.1 p.1 with e|e
  · exact combine_ordered P f b d c e ht u v
  · exact combine_ordered P f d b a e (t:=1-t)
      ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩ (by linarith only [u]) (by linarith only [v])

variable [∀ i, DecidableEq (X i)]

theorem G_lower {r : ℝ} (hr : 0 ≤ r) : Achieves P f (r,G P f r) := by
  classical
  rcases hr.eq_or_lt with e|e
  · have h := DelayedInformation.separate_le_joint P f hr
    rw [joint_value P f hr] at h
    have u := (h.trans (min_le_left _ _)).trans e.ge
    refine ⟨0,le_rfl,fun n _ => ?_⟩
    change n * G P f r - 0 * _ ≤ V P f n (states (n*r))
    rw [zero_mul,sub_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) u).trans (V_nonneg P f n _ (states_pos _))
  rw [G,cardinality,sep_eq]
  apply achieve_best _ _ (compact_sep (V:=Cap X) (independent P) f) _ _ e
  · let x : ∀ i, Cap X i := fun _ => .inr true
    have m : pt (independent P) f (code (fun _ => x)) ∈ sepSet (independent P) f (Cap X) := by
      refine ⟨fun i => code (fun _ => x i),fun i => code_ok _,?_⟩
      apply congrArg (pt (independent P) f)
      funext a u
      simp only [together,code,Fintype.prod_boole,funext_iff]
    rwa [code_zero] at m
  · rintro _ ⟨K,hk,rfl⟩
    change 0 ≤ rate (independent P) (together K) ∧ Achieves P f (pt (independent P) f (together K))
    unfold pt
    rw [rate_product P K hk]
    refine ⟨sum_nonneg fun i _ => ?_,code_point P f K hk⟩
    obtain ⟨_,_,_,_,_,_,w⟩ := lemma2 (P i) (K i) (hk i)
    exact w.nonneg

#print axioms G_lower
end DelayedInformation.Blocks

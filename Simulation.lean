import FiniteEvents
import Ranks

/-! Finite functional representation with a conditional expected rank.
The finite design is sampled independently of the channel input. -/
noncomputable section
open Finset Real
open scoped Classical
namespace DelayedInformation.Clocks

variable {X U D : Type} [Fintype U] [DecidableEq U] [Fintype D]

structure Simulation (K : X → U → ℝ) (Q : U → ℝ) (P : Source D) where
  pick : X → D → U
  index : D → U → Fin (Fintype.card U)
  injective : ∀ d, Function.Injective (index d)
  law : ∀ x, mass P (pick x) = K x
  rank : ∀ x u, 0 < K x u →
    (∑ d ∈ cell (pick x) u, P.p d * ((index d u).val:ℝ)) ≤ K x u * (K x u / Q u)

def bump (p Q : U → ℝ) (u : U) (v : Option U) (i : U) :=
  p i + if v = some i then Q i * (p u / Q u) else 0

omit [Fintype U] [DecidableEq U] in
theorem score_lt {p t : U → ℝ} (ht : ∀ u, 0 < t u) {v u : U}
    (h : p v * t u < p u * t v) : p v / t v < p u / t u :=
  (div_lt_div_iff₀ (ht v) (ht u)).mpr h

omit [Fintype U] in
theorem won {p t : U → ℝ} (ht : ∀ u, 0 < t u) (Q : U → ℝ) (hq : ∀ i, 0 ≤ Q i)
    (hp : ∀ i, 0 ≤ p i) (u : U) (v : Option U) (h : beats (bump p Q u v) u t)
    (off : v ≠ some u) : ∀ j, j ≠ u → p j / t j < p u / t u := by
  intro j ne
  have w := h j ne
  simp only [bump,if_neg off,add_zero] at w
  apply score_lt ht
  apply lt_of_le_of_lt _ w
  apply mul_le_mul_of_nonneg_right _ (ht u).le
  exact le_add_of_nonneg_right (by split; exact mul_nonneg (hq _) (div_nonneg (hp _) (hq _)); exact le_rfl)

theorem rank_estimate (P : Source D) (f : D → U) (s : D → U → ℝ)
    (Q : U → ℝ) (u : U) (hq : ∑ v, Q v = 1) {b : ℝ}
    (bound : ∀ v, (∑ d ∈ cell f u, if prior (s d) v u then P.p d else 0) ≤ Q v*b) :
    (∑ d ∈ cell f u, P.p d * ((place (s d) u).val:ℝ)) ≤ b := by
  simp only [place_sum,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  apply (sum_le_sum (s:=univ) fun v _ => bound v).trans
  rw [← sum_mul,hq,one_mul]

variable [Fintype X]
theorem simulate (K : X → U → ℝ) (hk : Stoch K) (Q : U → ℝ)
    (hq : ∀ u, 0 ≤ Q u) (norm : ∑ u, Q u = 1)
    (support : ∀ x u, 0 < K x u → 0 < Q u) :
    ∃ (D : Type) (_ : Fintype D) (P : Source D), Nonempty (Simulation K Q P) := by
  let I := X × U × Option U
  let r := fun i : I => bump (K i.1) Q i.2.1 i.2.2
  have nn (i : I) (u : U) : 0 ≤ r i u := by
    unfold r bump
    apply add_nonneg ((hk _).1 _)
    split
    · exact mul_nonneg (hq _) (div_nonneg ((hk _).1 _) (hq _))
    · exact le_rfl
  obtain ⟨D,inst,P,t,ht,lower⟩ := sample r (fun i => i.2.1) nn
  letI : Nonempty U := by
    by_contra he
    haveI := not_nonempty_iff.mp he
    simp at norm
  have best (x : X) (d : D) : ∃ u, ∀ v, K x v / t d v ≤ K x u / t d u := by
    obtain ⟨u,_,a⟩ := exists_max_image univ (fun v => K x v / t d v) univ_nonempty
    exact ⟨u,fun v => a v (mem_univ _)⟩
  choose f opt using best
  have chosen (x u v d) (off : v ≠ some u) (h : beats (bump (K x) Q u v) u (t d)) :
      f x d = u := by
    by_contra ne
    exact not_le_of_gt (won (ht d) Q hq (hk x).1 u v h off _ ne) (opt x d u)
  have law (x : X) : mass P (f x) = K x := by
    have le (u) : K x u ≤ mass P (f x) u := by
      rcases ((hk x).1 u).eq_or_lt with e|pos
      · exact e.symm.trans_le (Blocks.mass_nonneg _ _ _)
      have e := lower (x,u,none) (by simpa [r,bump] using pos)
      have eq : r (x,u,none) = K x := by funext j; simp [r,bump]
      rw [eq,(hk x).2,div_one] at e
      rw [mass,cell,sum_filter]
      apply e.trans
      apply sum_le_sum
      intro d _
      split
      next h => rw [if_pos (chosen x u none d (by simp) (by rw [← eq] at h; exact h))]
      next => split; exact (P.pos _).le; exact le_rfl
    have z : ∑ u, (mass P (f x) u - K x u) = 0 := by
      rw [sum_sub_distrib,Blocks.mass_total,(hk x).2,sub_self]
    exact funext fun u => sub_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (le i))).mp z u (mem_univ _))
  let s := fun d u => Q u / t d u
  refine ⟨D,inst,P,⟨f,fun d => place (s d),fun d => unique_place _,law,?_⟩⟩
  intro x u pos
  apply rank_estimate P (f x) s Q u norm
  intro v
  have b : 0 ≤ Q v * (K x u * (K x u/Q u)) :=
    mul_nonneg (hq _) (mul_nonneg pos.le (div_nonneg pos.le (hq _)))
  by_cases e : v = u
  · subst v
    simpa [strict] using b
  let c := Q v * (K x u / Q u)
  have pc : 0 ≤ c := mul_nonneg (hq v) (div_nonneg pos.le (hq u))
  let p := bump (K x) Q u (some v)
  have pu : p u = K x u := by simp [p,bump,e]
  have pv : p v = K x v + c := by simp [p,bump,c]
  have sum : ∑ j, p j = 1+c := by simp [p,bump,sum_add_distrib,(hk x).2,c]
  have a := lower (x,u,some v) (show 0 < p u by rwa [pu])
  change p u / (∑ j, p j) ≤ ∑ d, if beats p u (t d) then P.p d else 0 at a
  rw [pu,sum] at a
  have safe (d) (h : beats p u (t d)) : ¬prior (s d) v u := by
    have l := h v e
    rw [pu,pv] at l
    have z : c * t d u < K x u * t d v := by
      linarith only [l,mul_nonneg ((hk x).1 v) (ht d u).le]
    have hq' := support x u pos
    have eq : c * t d u = K x u / Q u * (Q v * t d u) := by unfold c; ring
    rw [eq] at z
    have w : Q v * t d u < Q u * t d v := by
      apply (mul_lt_mul_iff_of_pos_left (div_pos pos hq')).mp
      rw [← mul_assoc _ (Q u),div_mul_cancel₀ _ hq'.ne']
      exact z
    have lt : s d v < s d u := score_lt (ht d) w
    exact fun z => z.elim (not_lt_of_ge lt.le) (fun e => lt.ne e.1.symm)
  have dis : (∑ d ∈ cell (f x) u, if prior (s d) v u then P.p d else 0) +
      (∑ d, if beats p u (t d) then P.p d else 0) ≤ mass P (f x) u := by
    rw [mass,cell,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro d _
    by_cases h : beats p u (t d)
    · have w := chosen x u (some v) d (by simp [e]) h
      simp [w,h,safe d h]
    · simp only [if_neg h,add_zero]
      split
      · split; exact le_rfl; exact (P.pos d).le
      · exact le_rfl
  rw [law] at dis
  have u' : K x u * (1-c) ≤ K x u / (1+c) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg pos.le (sq_nonneg c)]
  have zz : Q v * (K x u * (K x u/Q u)) = K x u * c := by unfold c; ring
  rw [zz]
  linarith only [dis,a,u']

#print axioms simulate
end DelayedInformation.Clocks

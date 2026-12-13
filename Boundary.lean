import Info

/-! The two supporting lines of the deterministic prediction region. -/
noncomputable section
open Finset Real
namespace DelayedInformation

variable {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] [DecidableEq Y]
variable (P : Source X) (f : X → Y) (K : X → V → ℝ)

def Flat : Prop := ∀ x z, f x = f z → K x = K z
def Reads : Prop := ∀ x z u, 0 < K x u → 0 < K z u → f x = f z

omit [Fintype Y] in
theorem rowSum (hk : Stoch K) (y : Y) : ∑ u, joint P f K y u = mass P f y := by
  unfold joint mass
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [← mul_sum, (hk x).2, mul_one]

omit [Fintype V] in
theorem colSum (u : V) : ∑ y, joint P f K y u = out P K u :=
  sum_cells f (fun x => P.p x * K x u)

omit [Fintype Y] in
theorem joint_nonneg (hk : Stoch K) (y : Y) (u : V) :
    0 ≤ joint P f K y u :=
  sum_nonneg fun x _ => mul_nonneg (P.pos x).le ((hk x).1 u)

omit [Fintype Y] in
theorem joint_pos_iff (hk : Stoch K) (y : Y) (u : V) :
    0 < joint P f K y u ↔ ∃ x, f x = y ∧ 0 < K x u := by
  constructor
  · intro h
    by_contra! hn
    exact (not_le_of_gt h) (sum_nonpos fun x hx => mul_nonpos_of_nonneg_of_nonpos
      (P.pos x).le (hn x (mem_cell.mp hx)))
  · rintro ⟨x, hx, h⟩
    exact (mul_pos (P.pos x) h).trans_le (single_le_sum
      (f := fun t => P.p t * K t u) (fun t _ => mul_nonneg (P.pos t).le ((hk t).1 u))
      (mem_cell.mpr hx))

def gap (y : Y) (u : V) :=
  split (mass P f y) (joint P f K y u) -
    ∑ x ∈ cell f y, P.p x * negMulLog (K x u)

theorem gap_sum (hk : Stoch K) :
    (∑ y, ∑ u, gap P f K y u) = rate P K - value P f K := by
  have h (y : Y) : (∑ u, gap P f K y u) =
      ((∑ u, negMulLog (joint P f K y u)) - negMulLog (mass P f y)) -
      ∑ x ∈ cell f y, P.p x * ∑ u, negMulLog (K x u) := by
    unfold gap
    rw [sum_sub_distrib, sum_split _ _ (rowSum P f K hk y), sum_comm (s := univ)
      (t := cell f y)]
    simp only [mul_sum]
  simp_rw [h]
  rw [sum_sub_distrib, sum_sub_distrib, sum_cells]
  unfold rate value residual H
  ring

theorem dataProcessing (hk : Stoch K) :
    value P f K ≤ rate P K ∧ (value P f K = rate P K ↔ Flat f K) := by
  have h (y : Y) (u : V) : 0 ≤ gap P f K y u ∧
      (gap P f K y u = 0 ↔ ∀ x ∈ cell f y, ∀ z ∈ cell f y, K x u = K z u) :=
    local_gap P (cell f y) (fun x => K x u) (fun x => (hk x).1 u)
  have nh (y : Y) (_ : y ∈ univ) := sum_nonneg fun u (_ : u ∈ univ) => (h y u).1
  rw [← sub_nonneg, eq_comm, ← sub_eq_zero, ← gap_sum P f K hk,
    sum_eq_zero_iff_of_nonneg nh]
  refine ⟨sum_nonneg nh, ?_⟩
  constructor
  · intro e x z hx
    funext u
    have g := (sum_eq_zero_iff_of_nonneg (fun v _ => (h (f x) v).1)).mp
      (e (f x) (mem_univ _)) u (mem_univ _)
    exact (h (f x) u).2.mp g x (mem_cell.mpr rfl) z (mem_cell.mpr hx.symm)
  · intro he y _
    exact sum_eq_zero fun u _ => (h y u).2.mpr fun x hx z hz =>
      congrFun (he x z ((mem_cell.mp hx).trans (mem_cell.mp hz).symm)) u

theorem residual_sum : residual P f K =
    ∑ u, ∑ y, split (out P K u) (joint P f K y u) := by
  unfold residual
  rw [sum_comm]
  simp_rw [fun u => sum_split (fun y => joint P f K y u) _ (colSum P f K u)]
  rw [sum_sub_distrib]

theorem saturation (hk : Stoch K) :
    value P f K ≤ H P f ∧ (value P f K = H P f ↔ Reads f K) := by
  have hn := joint_nonneg P f K hk
  have hle (y : Y) (u : V) : joint P f K y u ≤ out P K u := by
    rw [← colSum P f K u]
    exact single_le_sum (fun z _ => hn z u) (mem_univ _)
  have h (u : V) (y : Y) := split_spec (hn y u) (hle y u)
  have nh (u : V) (_ : u ∈ univ) := sum_nonneg fun y (_ : y ∈ univ) => (h u y).1
  unfold value
  rw [sub_le_self_iff, sub_eq_self, residual_sum, sum_eq_zero_iff_of_nonneg nh]
  refine ⟨sum_nonneg nh, ?_⟩
  constructor
  · intro eq x z u hx hz
    have g := (sum_eq_zero_iff_of_nonneg (fun y _ => (h u y).1)).mp
      (eq u (mem_univ _)) (f x) (mem_univ _)
    have hp := (joint_pos_iff P f K hk (f x) u).mpr ⟨x, rfl, hx⟩
    have hp' := (joint_pos_iff P f K hk (f z) u).mpr ⟨z, rfl, hz⟩
    have e := ((h u (f x)).2.mp g).resolve_left hp.ne'
    by_contra hne
    have le : joint P f K (f x) u + joint P f K (f z) u ≤ out P K u := by
      rw [← colSum P f K u, ← sum_pair (f := fun y => joint P f K y u) hne]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hn y u
    linarith
  · intro rd u _
    refine sum_eq_zero fun y _ => (h u y).2.mpr ?_
    rcases (hn y u).eq_or_lt with e|hp
    · exact Or.inl e.symm
    obtain ⟨x,hx,px⟩ := (joint_pos_iff P f K hk y u).mp hp
    right
    rw [← colSum P f K u]
    symm
    apply sum_eq_single_of_mem y (mem_univ _)
    intro y' _ ne
    exact (hn y' u).eq_or_lt.elim Eq.symm fun pos => by
      obtain ⟨z,hz,pz⟩ := (joint_pos_iff P f K hk y' u).mp pos
      exact (ne (hz.symm.trans ((rd z x u pz px).trans hx))).elim

end DelayedInformation

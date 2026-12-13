import Dispersion

/-! The rounded bit width loses less than one bit. The tangent inequality
on each winner cell gives the other bit in the log moment. -/
noncomputable section
open Real Finset
namespace DelayedInformation.Blocks

variable {Ω U X D : Type} [Fintype Ω] [Fintype U] [DecidableEq U]
variable [Fintype X] [Fintype D]

def quotient {N : ℕ} (B : ℕ) (i : Fin N) : Fin N :=
  ⟨i.val / B, (Nat.div_le_self _ _).trans_lt i.isLt⟩

theorem quotient_tangent (P : Source Ω) (s : Finset Ω) (N B : ℕ)
    (hb : 0 < B) (i : Ω → Fin N) (q : ℝ) (hq : 0 ≤ q)
    (h : ∑ x ∈ s, P.p x * ((i x).val:ℝ) ≤ (∑ x ∈ s, P.p x) * q) :
    (∑ x ∈ s, P.p x * log (((quotient B (i x)).val:ℝ)+1)) ≤
      (∑ x ∈ s, P.p x) * log (1 + q/B) := by
  let c := 1 + q/B
  have pos : (0:ℝ) < B := by exact_mod_cast hb
  have hc : 0 < c := by unfold c; positivity
  have step (x) (_ : x ∈ s) : c * (P.p x * log (((quotient B (i x)).val:ℝ)+1)) ≤
      c * (P.p x * log c) + ((P.p x * (i x).val) / B - P.p x * (q/B)) := by
    let j := ((quotient B (i x)).val:ℝ)
    have l : j ≤ (i x).val / (B:ℝ) := by
      rw [le_div_iff₀ pos]
      change (((i x).val / B:ℕ):ℝ) * B ≤ (i x).val
      exact_mod_cast Nat.div_mul_le_self (i x).val B
    have pj : 0 < j+1 := by unfold j; positivity
    have a := log_le_sub_one_of_pos (div_pos pj hc)
    rw [log_div pj.ne' hc.ne'] at a
    have b := mul_le_mul_of_nonneg_right a hc.le
    rw [sub_mul _ 1,div_mul_cancel₀ _ hc.ne',one_mul] at b
    have z : (log (j+1) - log c)*c ≤ (i x).val / (B:ℝ) - q/B := by
      apply b.trans
      unfold c
      linarith only [l]
    rw [mul_div_assoc]
    change c*(P.p x * log (j+1)) ≤ _
    linarith only [mul_le_mul_of_nonneg_left z (P.pos x).le]
  have a := sum_le_sum step
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_mul,sum_sub_distrib,← DelayedInformation.sum_div,
    ← sum_mul] at a
  have le := div_le_div_of_nonneg_right h pos.le
  rw [mul_div_assoc] at le
  apply (mul_le_mul_iff_of_pos_left hc).mp
  change _ ≤ c * (_ * log c)
  exact a.trans (add_le_of_nonpos_right (sub_nonpos.mpr le))

variable (P : Source X) (K : X → U → ℝ) (W : Source D) (f : X → D → U)
    (i : D → U → Fin (Fintype.card U))

def discarded (B : ℕ) (z : X × D) := quotient B (i z.2 (simulated f z))

theorem discarded_bound (hk : Stoch K) (hr : 0 ≤ rate P K)
    (law : ∀ x, mass W (f x) = K x)
    (rk : ∀ x u, 0 < K x u →
      (∑ d ∈ cell (f x) u, W.p d * ((i d u).val:ℝ)) ≤ K x u * (K x u / out P K u)) :
    H (cross P W) (discarded f i (states (rate P K))) ≤ allowance (spread P K) := by
  let B := states (rate P K)
  have hb : 0 < B := states_pos _
  have pb : (0:ℝ) < B := by exact_mod_cast hb
  let j := discarded f i B
  have step (x : X) (u : U) :
      (∑ d ∈ cell (f x) u, W.p d * log (((j (x,d)).val:ℝ)+1)) ≤
        K x u * (2*log 2 + max (density P K x u - rate P K) 0) := by
    have m : ∑ d ∈ cell (f x) u, W.p d = K x u := congrFun (law x) u
    rcases ((hk x).1 u).eq_or_lt with e|p
    · have empty : cell (f x) u = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨d,hd⟩
        have a := mass_here W (f x) d
        rw [mem_cell.mp hd,law,← e] at a
        exact lt_irrefl _ a
      simp [empty,← e]
    have po := out_pos P K hk x u p
    have pr := div_pos p po
    have a := quotient_tangent W (cell (f x) u) _ B hb (fun d => i d u)
      _ pr.le (by rw [m]; exact rk x u p)
    rw [m] at a
    apply le_trans _ (a.trans (mul_le_mul_of_nonneg_left _ p.le))
    · exact le_of_eq (sum_congr rfl fun d hd => by simp only [j,discarded,simulated,mem_cell.mp hd])
    let v := (K x u / out P K u) / B
    have pv : 0 < v := div_pos pr pb
    have lv : log v = density P K x u - log B := by
      unfold v density
      rw [log_div pr.ne' pb.ne',log_div p.ne' po.ne']
    change log (1+v) ≤ _
    rcases le_total v 1 with h|h
    · have l := log_le_log (by positivity : 0 < 1+v) (by linarith : 1+v ≤ 2)
      exact l.trans (by linarith only [log2_pos,le_max_right (density P K x u - rate P K) 0])
    · have l := log_le_log (by positivity : 0 < 1+v) (by linarith : 1+v ≤ 2*v)
      rw [log_mul (by norm_num) pv.ne',lv] at l
      have r : rate P K - log 2 ≤ log B := (rounding hr).1
      linarith only [l,r,le_max_left (density P K x u - rate P K) 0]
  apply both_bounds _ _ (by unfold spread; positivity)
  change avg (cross P W) (fun z => log (((j z).val:ℝ)+1)) ≤ _
  rw [avg_cross]
  have a (x : X) : (∑ d, W.p d * log (((j (x,d)).val:ℝ)+1)) ≤
      2*log 2 + ∑ u, K x u * max (density P K x u - rate P K) 0 := by
    rw [← sum_cells (f x) (fun d => W.p d * log (((j (x,d)).val:ℝ)+1))]
    apply (sum_le_sum fun u _ => step x u).trans
    simp only [mul_add,sum_add_distrib,← sum_mul,(hk x).2,one_mul]
    exact le_rfl
  apply (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (a x) (P.pos x).le).trans
  simp only [mul_add,sum_add_distrib,← sum_mul,P.total,one_mul]
  exact add_le_add le_rfl (excess_mean P K W f law)

#print axioms discarded_bound
end DelayedInformation.Blocks

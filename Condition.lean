import Extremes

/-! Finite conditional entropy as optimal log loss. The predictor may be
subnormalised, and may assign zero probability away from the support. -/
noncomputable section
open Finset Real
namespace DelayedInformation
namespace Blocks

variable {Ω A B D : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype D]
variable [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable (P : Source Ω) (a : Ω → A) (b : Ω → B)

def pair (f : Ω → A) (g : Ω → B) (x : Ω) := (f x,g x)
scoped infixr:65 " &ₘ " => DelayedInformation.Blocks.pair

def cond := H P (a &ₘ b) - H P b

omit [Fintype A] in
theorem mass_nonneg (u : A) : 0 ≤ mass P a u :=
  sum_nonneg fun x _ => (P.pos x).le

omit [Fintype A] in
theorem mass_here (x : Ω) : 0 < mass P a (a x) :=
  (P.pos x).trans_le (single_le_sum (fun z _ => (P.pos z).le) (mem_cell.mpr rfl))

theorem weighted (g : A → ℝ) :
    (∑ x, P.p x * g (a x)) = ∑ u, mass P a u * g u := by
  rw [← sum_cells a (fun x => P.p x * g (a x))]
  exact sum_congr rfl fun u _ => by
    unfold mass
    rw [sum_mul]
    exact sum_congr rfl fun x h => by rw [mem_cell.mp h]

theorem expand :
    H P a = ∑ x, P.p x * (-log (mass P a (a x))) := by
  rw [weighted P a (fun u => -log (mass P a u))]
  simp [H,negMulLog_def]

theorem mass_total : ∑ u, mass P a u = 1 := (sum_cells a P.p).trans P.total

omit [Fintype B] in
theorem pair_sum (v : B) : (∑ u, mass P (a &ₘ b) (u,v)) = mass P b v := by
  simp only [mass,cell,sum_filter,pair,Prod.mk.injEq,ite_and]
  rw [sum_comm]
  simp

def pred (v : B) (u : A) := mass P (a &ₘ b) (u,v) / mass P b v

omit [Fintype A] [Fintype B] in
theorem pred_pos (x : Ω) : 0 < pred P a b (b x) (a x) :=
  div_pos (mass_here P (a &ₘ b) x) (mass_here P b x)

omit [Fintype A] [Fintype B] in
theorem pred_nn (v : B) (u : A) : 0 ≤ pred P a b v u :=
  div_nonneg (mass_nonneg P _ _) (mass_nonneg P _ _)

omit [Fintype B] in
theorem pred_sum (v : B) : ∑ u, pred P a b v u ≤ 1 := by
  unfold pred
  rw [← DelayedInformation.sum_div, pair_sum]
  by_cases h : mass P b v = 0
  · simp [h]
  · exact (div_self h).le

theorem cond_expand :
    cond P a b = ∑ x, P.p x * (-log (pred P a b (b x) (a x))) := by
  rw [cond, expand, expand, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  change _ = P.p x * (-log (mass P (a &ₘ b) ((a &ₘ b) x) / mass P b (b x)))
  rw [log_div (mass_here P _ _).ne' (mass_here P _ _).ne']
  ring

theorem score_bound (q : B → A → ℝ) (nn : ∀ v u, 0 ≤ q v u)
    (norm : ∀ v, ∑ u, q v u ≤ 1) (pos : ∀ x, 0 < q (b x) (a x)) :
    cond P a b ≤ ∑ x, P.p x * (-log (q (b x) (a x))) := by
  let g := fun t : A × B => q t.2 t.1 * mass P b t.2 / mass P (a &ₘ b) t
  have hg : (∑ x, P.p x * g ((a &ₘ b) x)) ≤ 1 := by
    rw [weighted, Fintype.sum_prod_type, sum_comm, ← mass_total P b]
    apply sum_le_sum
    intro v _
    calc
      _ ≤ ∑ u, q v u * mass P b v := by
        apply sum_le_sum
        intro u _
        dsimp [g]
        rcases (mass_nonneg P (a &ₘ b) (u,v)).eq_or_lt with e|hp
        · rw [← e,zero_mul]
          exact mul_nonneg (nn v u) (mass_nonneg P _ _)
        · rw [mul_div_cancel₀ _ hp.ne']
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (mass_nonneg P _ _) (norm v)
  have t (x : Ω) : -log (pred P a b (b x) (a x)) ≤
      -log (q (b x) (a x)) + (g ((a &ₘ b) x) - 1) := by
    have h := log_le_sub_one_of_pos (div_pos (pos x) (pred_pos P a b x))
    rw [log_div (pos x).ne' (pred_pos P a b x).ne'] at h
    have e : q (b x) (a x) / pred P a b (b x) (a x) = g ((a &ₘ b) x) :=
      div_div_eq_mul_div _ _ _
    rw [e] at h
    linarith
  rw [cond_expand]
  refine (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (t x) (P.pos x).le)).trans ?_
  simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,P.total]
  exact add_le_of_nonpos_right (sub_nonpos.mpr hg)

theorem cond_refine (d : Ω → D) (h : ∀ x z, d x = d z → b x = b z) :
    cond P a d ≤ cond P a b := by
  classical
  letI : Nonempty Ω := by
    by_contra he
    haveI := not_nonempty_iff.mp he
    have := P.total
    simp at this
  let g := fun v => b (Function.invFun d v)
  have e (x) : g (d x) = b x := h _ _ (Function.invFun_eq ⟨x,rfl⟩)
  have pos (x) : 0 < pred P a b (g (d x)) (a x) := by rw [e]; exact pred_pos P a b x
  have t := score_bound P a d (fun v => pred P a b (g v))
    (fun _ => pred_nn P a b _) (fun _ => pred_sum P a b _) pos
  rw [cond_expand P a b]
  simpa only [e] using t

theorem cond_nn : 0 ≤ cond P a b :=
  sub_nonneg.mpr (coarsen P b (a &ₘ b) (fun _ _ e => congrArg Prod.snd e)).1

theorem cond_of_function (h : ∀ x z, b x = b z → a x = a z) : cond P a b = 0 :=
  sub_eq_zero.mpr ((coarsen P b (a &ₘ b) (fun _ _ e => congrArg Prod.snd e)).2.mpr
    (fun x z e => Prod.ext (h x z e) e)).symm

theorem sameH (h : ∀ x z, a x = a z ↔ b x = b z) : H P a = H P b :=
  (coarsen P a b (fun x z => (h x z).mpr)).2.mpr (fun x z => (h x z).mp)

theorem swapH : H P (a &ₘ b) = H P (b &ₘ a) :=
  sameH _ _ _ (by simp [pair,and_comm])

theorem chain (d : Ω → D) :
    cond P (a &ₘ b) d = cond P b d + cond P a (b &ₘ d) := by
  have e : H P ((a &ₘ b) &ₘ d) = H P (a &ₘ b &ₘ d) :=
    sameH _ _ _ (by simp [pair,and_assoc])
  unfold cond
  rw [e]
  ring

theorem entropy_cap [Nonempty A] : H P a ≤ log (Fintype.card A) := by
  let q := (Fintype.card A : ℝ)⁻¹
  have hp : (0:ℝ) < Fintype.card A := by positivity
  have h := score_bound P a (fun _ => ()) (fun _ _ => q)
    (fun _ _ => (inv_pos.mpr hp).le)
    (fun _ => by simp [q,hp.ne']) (fun _ => inv_pos.mpr hp)
  have hz : H P (fun _ => ()) = 0 := by simp [H,mass,cell,P.total]
  have he : H P (a &ₘ fun _ => ()) = H P a := sameH _ _ _ (by simp [pair])
  simpa only [cond,he,hz,sub_zero,← sum_mul,P.total,one_mul,q,log_inv,neg_neg] using h

end Blocks
end DelayedInformation

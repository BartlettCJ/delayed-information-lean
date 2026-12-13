import Tilt
import Endpoints

/-! One deterministic code gives both entropy estimates. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

theorem soft_mono {x y : ℝ} (h : x ≤ y) :
    log (1 + exp x) ≤ log (1 + exp y) :=
  log_le_log (by positivity) (add_le_add_left (exp_le_exp.mpr h) _)

theorem sum_ratio {m p q : ℝ} (hm : 0 < m) (hp : 0 < p) (hq : 0 < q) (h : m ≤ p+q) :
    log m - log p ≤ log (1 + exp (log q - log p)) := by
  rw [exp_sub,exp_log hq,exp_log hp,← log_div hm.ne' hp.ne']
  exact log_le_log (div_pos hm hp) (by rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',one_mul]; exact h)

variable {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
variable (P : Source Ω) (a : Ω → A)

def joint (B : ℕ) := H P a - loss P a (Fin B)

theorem joint_opt {B : ℕ} (hb : 1 ≤ B) :
    IsGreatest (Set.range (fun m : Ω → Fin B => H P a - cond P a m)) (joint P a B) := by
  letI : Nonempty (Fin B) := ⟨⟨0,hb⟩⟩
  obtain ⟨g,hg⟩ := loss_attained P a (Fin B)
  constructor
  · refine ⟨g ∘ a,?_⟩
    change H P a - cond P a (g ∘ a) = _
    rw [mutual_symm,cond_of_function P (g ∘ a) a (fun _ _ e => congrArg g e),joint,hg]
    ring
  · rintro _ ⟨m,rfl⟩
    exact sub_le_sub_left (loss_le P a m) _

theorem joint_cap {B : ℕ} (hb : 1 ≤ B) :
    joint P a B ≤ log B ∧ joint P a B ≤ H P a := by
  letI : Nonempty (Fin B) := ⟨⟨0,hb⟩⟩
  have e := loss_width P a (Fin B)
  rw [Fintype.card_fin] at e
  exact ⟨sub_le_comm.mp e,sub_le_self _ (loss_nn _ _ _)⟩

theorem joint_soft {B : ℕ} (hb : 1 ≤ B) :
    log B - joint P a B ≤ avg P (fun x => log (1 + exp (log B - surprise P a x))) ∧
    H P a - joint P a B ≤ avg P (fun x => log (1 + exp (surprise P a x - log B))) := by
  letI : Nonempty (Fin B) := ⟨⟨0,hb⟩⟩
  obtain ⟨g,hg⟩ := packed P a (Fin B)
  simp only [Fintype.card_fin] at hg
  have ge : avg P (surprise P (g ∘ a)) ≤ joint P a B := by
    change (∑ x, P.p x * -log (mass P (g ∘ a) ((g ∘ a) x))) ≤ _
    rw [← expand,joint]
    linarith only [loss_map P a g]
  have pos : (0:ℝ) < B := by exact_mod_cast hb
  constructor
  · apply (sub_le_sub_left ge _).trans
    conv_lhs => lhs; rw [← avg_const P (log B)]
    rw [← avg_sub]
    apply avg_le
    intro x
    have e := sum_ratio (mass_here P (g ∘ a) x) (inv_pos.mpr pos) (mass_here P a x)
      (by rw [add_comm]; exact hg x)
    rw [log_inv] at e
    simp only [surprise,sub_neg_eq_add]
    rw [add_comm (log (B:ℝ)),add_comm (log (B:ℝ))]
    simpa only [sub_neg_eq_add] using e
  · apply (sub_le_sub_left ge _).trans
    have eq : H P a = avg P (surprise P a) := expand P a
    rw [eq,← avg_sub]
    apply avg_le
    intro x
    have e := sum_ratio (mass_here P (g ∘ a) x) (mass_here P a x) (inv_pos.mpr pos) (hg x)
    rw [log_inv] at e
    simp only [surprise,neg_sub_neg]
    rw [show -log (mass P a (a x)) - log B = -log (B:ℝ) - log (mass P a (a x)) by ring]
    exact e

omit [Fintype A] in
theorem repeat_sum (n : ℕ) (x : Fin n → Ω) :
    surprise (iid P n) (repeatMap a n) x = ∑ k, surprise P a (x k) := by
  simp only [surprise,repeat_mass,repeatMap]
  rw [Real.log_prod _ _ (fun k _ => (mass_here P a (x k)).ne'),sum_neg_distrib]

theorem below_entropy {r : ℝ} (hr : r < H P a) (k : ℝ) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ n B : ℕ, 1 ≤ B → log B ≤ n*r+k →
      log B - joint (iid P n) (repeatMap a n) B ≤ C*q^n := by
  have h : avg P (fun x => r - surprise P a x) < 0 := by
    rw [avg_sub,avg_const]
    exact sub_neg.mpr (hr.trans_eq (expand P a))
  obtain ⟨C,q,hc,hq,u,e⟩ := log_walk _ _ h k
  refine ⟨C,q,hc,hq,u,fun n B hb b =>
    (joint_soft _ _ hb).1.trans (le_trans (avg_le _ ?_) (e n))⟩
  intro x
  apply soft_mono
  rw [repeat_sum]
  simp only [walk,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [b]

theorem above_entropy {r : ℝ} (hr : H P a < r) (k : ℝ) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ n B : ℕ, 1 ≤ B → n*r-k ≤ log B →
      H (iid P n) (repeatMap a n) - joint (iid P n) (repeatMap a n) B ≤ C*q^n := by
  have h : avg P (fun x => surprise P a x - r) < 0 := by
    rw [avg_sub,avg_const]
    exact sub_neg.mpr ((show H P a = avg P (surprise P a) from expand P a).symm.trans_lt hr)
  obtain ⟨C,q,hc,hq,u,e⟩ := log_walk _ _ h k
  refine ⟨C,q,hc,hq,u,fun n B hb b =>
    (joint_soft _ _ hb).2.trans (le_trans (avg_le _ ?_) (e n))⟩
  intro x
  apply soft_mono
  rw [repeat_sum]
  simp only [walk,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [b]

#print axioms joint_opt
#print axioms below_entropy
#print axioms above_entropy
end DelayedInformation.Blocks

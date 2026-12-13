import HashTable
import InformationTail

/-! An average over deterministic tables, conditional on arbitrary
side information, with the same design space at every prefix length. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω A B G : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype G]

theorem avg_swap (P : Source Ω) (R : Source G) (f : Ω → G → ℝ) :
    avg P (fun x => avg R (f x)) = avg R (fun g => avg P fun x => f x g) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem hash_log_average (R : Source G) (f : G → ℝ) (pos : ∀ g, 0 < f g)
    {t : ℝ} (ht : 0 < t) (h : avg R f ≤ t) : avg R (fun g => log (f g)) ≤ log t := by
  have e (g : G) : log (f g) ≤ log t + (t⁻¹ * f g - 1) := by
    have a := log_le_sub_one_of_pos (div_pos (pos g) ht)
    rw [log_div (pos g).ne' ht.ne',div_eq_inv_mul] at a
    linarith only [a]
  apply (avg_le R e).trans
  rw [avg_add,avg_const,avg_sub,avg_scale,avg_const]
  linarith only [mul_le_mul_of_nonneg_left h (inv_pos.mpr ht).le,inv_mul_cancel₀ ht.ne']

theorem slack_log {p k : ℝ} (hp : 0 < p) (hk : 0 < k) :
    log k + log (p+k⁻¹) ≤ log 2 + max (log k - -log p) 0 := by
  rw [← log_mul hk.ne' (by positivity),mul_add,mul_inv_cancel₀ hk.ne',sub_neg_eq_add,
    ← log_mul hk.ne' hp.ne']
  rcases le_total (k*p) 1 with h|h
  · exact (log_le_log (by positivity) (show k*p+1 ≤ 2 by linarith)).trans
      (le_add_of_nonneg_right (le_max_right _ _))
  · apply le_trans _ (add_le_add le_rfl (le_max_left _ _))
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by linarith)

variable (P : Source Ω) (a : Ω → A) (b : Ω → B) {l w : ℕ} (h : w ≤ l)

omit [Fintype B] in
theorem bin_mass (x : Ω) :
    let R := randomTable A l
    avg R (fun g => mass P ((readTable h g ∘ a) &ₘ b) ((readTable h g (a x)),b x)) ≤
      mass P (a &ₘ b) (a x,b x) + ((2:ℝ)^w)⁻¹ * mass P b (b x) := by
  intro R
  let f := fun (g : Table A l) (z : Ω) =>
    if readTable h g (a z) = readTable h g (a x) ∧ b z = b x then (1:ℝ) else 0
  have eq (g : Table A l) :
      mass P ((readTable h g ∘ a) &ₘ b) (readTable h g (a x),b x) = avg P (f g) := by
    simp only [mass,cell,sum_filter,avg,f,pair,Function.comp_apply,Prod.mk.injEq,
      mul_ite,mul_one,mul_zero]
  simp_rw [eq]
  rw [avg_swap R P f]
  have u (z) : avg R (fun g => f g z) ≤
      (if (a z,b z) = (a x,b x) then 1 else 0) +
      ((2:ℝ)^w)⁻¹ * (if b z = b x then 1 else 0) := by
    by_cases e : b z = b x
    · by_cases k : a z = a x
      · simp only [f,k,e,and_self,if_true,avg_const,mul_one]
        exact le_add_of_nonneg_right (by positivity)
      · simpa only [f,e,R,and_true,Prod.mk.injEq,k,if_false,if_true,mul_one,zero_add] using
          (pair_collision h (a z) (a x) k).le
    · simp [f,e,avg_const]
  apply (avg_le P u).trans_eq
  rw [avg_add,avg_scale]
  simp only [avg,mass,cell,sum_filter,pair,mul_ite,mul_one,mul_zero]

theorem hash_prefix :
    (w:ℝ)*log 2 - avg (randomTable A l) (fun g => cond P (readTable h g ∘ a) b) ≤
      log 2 + plus P (fun x => (w:ℝ)*log 2 - ci P a b x) := by
  let R := randomTable A l
  let F := fun (g : Table A l) (x : Ω) =>
    pred P (readTable h g ∘ a) b (b x) (readTable h g (a x))
  let t := (w:ℝ)*log 2
  have step (x : Ω) :
      t - avg R (fun g => -log (F g x)) ≤ log 2 + max (t - ci P a b x) 0 := by
    let p := pred P a b (b x) (a x)
    have hp : 0 < p := pred_pos P a b x
    have r : avg R (fun g => F g x) ≤ p + ((2:ℝ)^w)⁻¹ := by
      simp only [avg,F,p,pred,← mul_div_assoc,← DelayedInformation.sum_div]
      have e := div_le_div_of_nonneg_right (bin_mass P a b h x) (mass_here P b x).le
      rwa [add_div,mul_div_cancel_right₀ _ (mass_here P b x).ne'] at e
    have q := hash_log_average R (fun g => F g x) (fun g => pred_pos P (readTable h g ∘ a) b x)
      (by positivity) r
    have u := slack_log hp (show (0:ℝ) < 2^w by positivity)
    rw [log_pow] at u
    have eq : avg R (fun g => -log (F g x)) = -avg R (fun g => log (F g x)) := by
      simp only [avg,mul_neg,sum_neg_distrib]
    rw [eq,sub_neg_eq_add]
    exact (add_le_add le_rfl q).trans u
  have bnd := avg_le P step
  rw [avg_sub,avg_const,avg_add,avg_const] at bnd
  have u := avg_swap R P (fun g x => -log (F g x))
  rw [← u] at bnd
  simp_rw [← ci_avg]
  exact bnd

#print axioms hash_prefix
end DelayedInformation.Blocks


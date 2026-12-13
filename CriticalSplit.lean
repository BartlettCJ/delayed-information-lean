import ProductLaw

noncomputable section
open Real Finset
namespace DelayedInformation.Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable (P : ∀ i, Source (X i))

def criticalSize (n : ℕ) := states (n * jobEntropy P)
def roundDeficit (n : ℕ) := n * jobEntropy P - log (criticalSize P n)
def sepMain (n : ℕ) := gaussianTerm (totalSd P) n +
    roundDeficit P n / 2 - Fintype.card ι * log 2 / 2
def jointMain (n : ℕ) := gaussianTerm (√(totalVar P)) n + roundDeficit P n / 2 - log 2 / 2

omit [DecidableEq ι] in
theorem log_fit {m : ℕ} (d : Allocation ι m) : (∑ i, log (d.size i)) ≤ log m := by
  have p (i : ι) : 0 < (d.size i:ℝ) := by exact_mod_cast d.pos i
  rw [← Real.log_prod univ (fun i => (d.size i:ℝ)) (fun i _ => (p i).ne')]
  apply log_le_log (prod_pos fun i _ => p i)
  exact_mod_cast d.fits

omit [DecidableEq ι] in
theorem total_main {n : ℕ} (d : Allocation ι (criticalSize P n)) :
    (∑ i, mainTerm (P i) n (d.size i)) =
      sepMain P n + (log (criticalSize P n) - ∑ i, log (d.size i))/2 := by
  simp only [mainTerm,centralTerm,sepMain,totalSd,gaussianTerm,roundDeficit,jobEntropy,sum_sub_distrib,
    sum_add_distrib,← DelayedInformation.sum_div,← sum_mul,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  ring

def PenaltyBounds (n : ℕ) (K : ℝ) : Prop :=
  (∀ d : Allocation ι (criticalSize P n),
    sepMain P n - K/√(n:ℝ) ≤ sumLoss (blocks P n) (fun _ => id) d) ∧
  ∃ d : Allocation ι (criticalSize P n), (∀ i, ∃ k : ℕ, d.size i = 2^k) ∧
    sumLoss (blocks P n) (fun _ => id) d ≤ sepMain P n + K/√(n:ℝ)

theorem separate_expansion (s : ∀ i, 0 < variance (P i) id) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → K ≤ √(n:ℝ) → PenaltyBounds P n K := by
  have pos : 0 ≤ radius ι := by have := log2_pos; unfold radius; positivity
  choose k hk h using fun i => one_law (P i) (s i) (radius ι) pos
  let K := ∑ i, k i
  refine ⟨K,sum_nonneg (fun i _ => (hk i).le),fun n hn hK => ?_⟩
  have le (i) : k i ≤ √(n:ℝ) :=
    (single_le_sum (f:=k) (fun j _ => (hk j).le) (mem_univ i)).trans hK
  constructor
  · intro d
    have a := sum_le_sum (s:=univ) (fun i _ => (h i n hn (le i) _ (d.pos i)).1)
    rw [sum_sub_distrib,← DelayedInformation.sum_div,total_main P d] at a
    apply le_trans _ a
    exact sub_le_sub (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (log_fit d)) (by norm_num))) le_rfl
  obtain ⟨d,bit,total,bound⟩ := even_bits (fun i => H (P i) id) (fun i => H_nn _ _) n
  refine ⟨d,bit,?_⟩
  have a := sum_le_sum (s:=univ) (fun i _ => (h i n hn (le i) _ (d.pos i)).2 (bound i))
  rw [sum_add_distrib,← DelayedInformation.sum_div,total_main P d,total] at a
  change _ ≤ sepMain P n + (log (criticalSize P n) - log (criticalSize P n))/2 + K/√(n:ℝ) at a
  rw [sub_self,zero_div,add_zero] at a
  exact a

theorem joint_expansion [Nonempty ι] (s : ∀ i, 0 < variance (P i) id) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → K ≤ √(n:ℝ) →
      |loss (independent (blocks P n)) id (Fin (criticalSize P n)) - jointMain P n| ≤ K/√(n:ℝ) := by
  have v : 0 < variance (independent P) id := by
    rw [product_variance]
    exact sum_pos (fun i _ => s i) univ_nonempty
  obtain ⟨K,p,h⟩ := one_law (independent P) v (log 2) log2_pos.le
  refine ⟨K,p.le,fun n hn hk => ?_⟩
  have u := h n hn hk _ (states_pos (n*jobEntropy P))
  have r := rounding (mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ jobEntropy P from
    sum_nonneg (fun _ _ => H_nn _ _)))
  have m : mainTerm (independent P) n (criticalSize P n) = jointMain P n := by
    rw [mainTerm,centralTerm,product_h,product_variance]
    rfl
  change mainTerm _ n (criticalSize P n) - _ ≤ _ ∧ _ at u
  have a := u.1
  have b := u.2 (by rw [product_h,abs_le]; constructor <;> linarith only [r.1,r.2,log2_pos])
  rw [m] at a
  change _ ≤ mainTerm _ n (criticalSize P n) + _ at b
  rw [m] at b
  rw [array_loss,abs_le]
  unfold criticalSize
  constructor <;> linarith only [a,b]

#print axioms separate_expansion
#print axioms joint_expansion
end DelayedInformation.Blocks

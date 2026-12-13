import AllocationBounds
import LowerReduction

/-! Transfer from aggregation cost to the order of a saving. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

def RootOrder (g : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c*√(n:ℝ) ≤ g n ∧ g n ≤ C*√(n:ℝ)

def BoundedSaving (g : ℕ → ℝ) : Prop := ∃ K : ℝ, ∀ n : ℕ, 0 ≤ g n ∧ g n ≤ K

theorem root_of_bounds {g : ℕ → ℝ} {c C K : ℝ} (hc : 0 < c)
    (lower : ∀ n : ℕ, 1 ≤ n → c*√(n:ℝ)-K ≤ g n)
    (upper : ∀ n : ℕ, 1 ≤ n → g n ≤ C*√(n:ℝ)) : RootOrder g := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((K/(c/2))^2)
  refine ⟨c/2,C,by positivity,m+1,fun n hn => ⟨?_,upper n (by omega)⟩⟩
  have a : (K/(c/2))^2 ≤ (n:ℝ) := hm.le.trans (by exact_mod_cast show m ≤ n by omega)
  have b := (div_le_iff₀ (by positivity : 0 < c/2)).mp (le_sqrt_of_sq_le a)
  linarith only [b,lower n (by omega)]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable (P : ∀ i, Source (X i)) (t : ∀ i, X i → X i)

def EndpointOrder (g : ℕ → ℝ) : Prop :=
  ((∀ i, flatLabel (P i) (t i)) → BoundedSaving g) ∧
  ((∃ i, ¬flatLabel (P i) (t i)) → RootOrder g)

def atBudget (n : ℕ) := aggregate (blocks P n) (repeatLabel n t) (states (n * totalH P t))

omit [DecidableEq ι] in
theorem total_repeat (n : ℕ) :
    totalH (blocks P n) (repeatLabel n t) = n * totalH P t := by
  unfold totalH
  rw [mul_sum]
  exact sum_congr rfl fun i _ => repeat_entropy (P i) (t i) n

theorem at_bounds (n : ℕ) :
    (∀ i, centred (P i) (t i) n - 1 ≤ atBudget P t n) ∧
    atBudget P t n ≤ ∑ i, (centred (P i) (t i) n + 2*log 2) := by
  have e (i : ι) : H (blocks P n i) (repeatLabel n t i) = n * H (P i) (t i) :=
    repeat_entropy _ _ _
  unfold atBudget
  rw [← total_repeat]
  constructor
  · intro i
    have h := allocation_lower (blocks P n) (repeatLabel n t) i
    rw [e] at h
    exact h
  · have h := allocation_upper (blocks P n) (repeatLabel n t)
    simp_rw [e] at h
    exact h

theorem order_of_comparison (g : ℕ → ℝ) {a K : ℝ} (ha : 0 < a)
    (nn : ∀ n, 0 ≤ g n)
    (h : ∀ n, a * atBudget P t n - K ≤ g n ∧ g n ≤ atBudget P t n) :
    EndpointOrder P t g := by
  constructor
  · intro flat
    refine ⟨∑ _ : ι, 2*log 2,fun n => ⟨nn n,((h n).2.trans (at_bounds P t n).2).trans ?_⟩⟩
    exact sum_le_sum fun i _ => by rw [centred_flat _ _ (flat i),zero_add]
  · rintro ⟨i,hi⟩
    obtain ⟨c,hc,e⟩ := centred_order (P i) (t i) hi
    apply root_of_bounds (K := a+K) (C := ∑ j, (variance (P j) (t j)+1+2*log 2))
      (mul_pos ha hc)
    · intro n hn
      have u : c * √(n:ℝ) - 1 ≤ atBudget P t n :=
        (sub_le_sub ((e n hn).1) (le_refl (1:ℝ))).trans ((at_bounds P t n).1 i)
      linarith only [mul_le_mul_of_nonneg_left u ha.le,(h n).1]
    · intro n hn
      apply ((h n).2.trans (at_bounds P t n).2).trans
      rw [sum_mul]
      apply sum_le_sum
      intro j _
      rw [add_mul]
      exact add_le_add (centred_upper _ _ n hn)
        (le_mul_of_one_le_right (by have := log2_pos; positivity) (one_le_sqrt.mpr (by exact_mod_cast hn)))

#print axioms order_of_comparison
end DelayedInformation.Blocks

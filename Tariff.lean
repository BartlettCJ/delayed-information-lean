import Ledger

/-! The lower tariff is the least reset price still available. -/
noncomputable section
open Finset
namespace DelayedInformation.Ledger

def tariff (T : ℕ) (c : ℕ → ℝ) (t : ℕ) :=
  if h : t < T then ((Ico t T).image c).min' ((nonempty_Ico.mpr h).image c)
  else c (T-1)

variable {T : ℕ} (c : ℕ → ℝ)
theorem at_date {t : ℕ} (ht : t < T) :
    ∃ u, t ≤ u ∧ u < T ∧ c u = tariff T c t := by
  rw [tariff,dif_pos ht]
  obtain ⟨u,hu,eq⟩ := mem_image.mp (min'_mem ((Ico t T).image c) ((nonempty_Ico.mpr ht).image c))
  exact ⟨u,(mem_Ico.mp hu).1,(mem_Ico.mp hu).2,eq⟩

theorem tariff_le {t u : ℕ} (h : t ≤ u) (hu : u < T) : tariff T c t ≤ c u := by
  rw [tariff,dif_pos (h.trans_lt hu)]
  exact min'_le _ _ (mem_image_of_mem _ (mem_Ico.mpr ⟨h,hu⟩))

theorem increasing (t : ℕ) (ht : t < T) : tariff T c t ≤ tariff T c (t+1) := by
  by_cases h : t+1 < T
  · obtain ⟨u,a,b,e⟩ := at_date c h
    rw [← e]
    exact tariff_le c (by omega) b
  conv_rhs => rw [tariff,dif_neg h]
  exact tariff_le c (by omega) (by omega)

theorem tariff_positive (hc : ∀ t < T, 0 < c t) (t : ℕ) (ht : t < T) :
    0 < tariff T c t := by
  obtain ⟨u,_,a,e⟩ := at_date c ht
  rw [← e]
  exact hc _ a

variable {I : Type} [Fintype I] (d : I → ℕ)

def arrivals (x : I → ℝ) (t : ℕ) := ∑ i, if d i = t then x i else 0

theorem arrivals_mono {x y : I → ℝ} (h : ∀ i, x i ≤ y i) (t : ℕ) :
    arrivals d x t ≤ arrivals d y t := by
  apply sum_le_sum
  intro i _
  split
  · exact h _
  · exact le_rfl

theorem arrivals_nn {x : I → ℝ} (h : ∀ i, 0 ≤ x i) (t : ℕ) :
    0 ≤ arrivals d x t :=
  sum_nonneg fun i _ => by split; exact h _; exact le_rfl

theorem prices (hd : ∀ i, d i < T) (x y : I → ℝ) :
    (∑ t ∈ range T, c t * (arrivals d x t - arrivals d y t)) = ∑ i, c (d i) * (x i-y i) := by
  simp only [arrivals,← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (d i) (mem_range.mpr (hd i))]
  · simp
  · intro t _ ne
    simp [Ne.symm ne]

#print axioms prices
end DelayedInformation.Ledger

import EventLoss

/-! Single-job finite machine estimate, retaining all price-drop terms. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] {x : Ω → X} {r s k : ℝ}

variable (w : Window r s k) (c h κ : ℕ → ℝ) (D₀ L Q : ℝ)

def scheduledLoss (t : ℕ) :=
  w.V t + (if t = w.a then s else 0) - w.V (t+1) - (if t = w.d then r-k else 0)

def scheduleCost :=
  ∑ t ∈ range w.T, (c t * scheduledLoss w t + (h t+κ t) * w.V (t+1))

def atCut (t : ℕ) :=
  if t+1 = w.T then 0 else if t < w.a then 0 else if t < w.d then L else Q

def errorBill :=
  ∑ t ∈ range w.T, (if t = w.d then c t * (D₀ + atCut w L Q t)
    else max (c t - c (t+1) - h t) 0 * atCut w L Q t)

variable (P : Source Ω) (y : Ω → Y) (f : Nested x r s k)

def chargedCost :=
  ∑ t ∈ range w.T, (c t * resetAt P y w f t + h t * H P (jobState w f (t+1)) +
    κ t * log (states (w.V (t+1))))

variable {D : Type} [Fintype D] (R : Source D) (F : D → Nested x r s k)

def deficit (t : ℕ) := w.V t - avg R (fun d => H P (jobState w (F d) t))
def meanGain (t : ℕ) := avg R (fun d => chargeAt P y w (F d) t)

omit [Fintype X] [DecidableEq X] in
theorem zero_cut (t : ℕ) (e : w.V t = 0) : deficit w P R F t = 0 := by
  simp only [deficit,path_idle w _ P t e,e,avg_const,sub_zero]

omit [Fintype X] [DecidableEq X] in
theorem deficit_pos (t : ℕ) : 0 ≤ deficit w P R F t := by
  apply sub_nonneg.mpr
  exact (avg_le R (fun d => path_bound w (F d) P t)).trans_eq (avg_const _ _)

omit [Fintype X] [DecidableEq X] in
theorem def_gain (t : ℕ) : deficit w P R F t + meanGain w P y R F t =
    w.V t - avg R (fun d => cond P (jobState w (F d) t) y) := by
  simp only [deficit,meanGain,chargeAt,avg_sub]
  ring

omit [Fintype X] [DecidableEq X] in
theorem meanGain_pos (t : ℕ) : 0 ≤ meanGain w P y R F t :=
  avg_nn R fun _ => sub_nonneg.mpr (cond_le _ _ _)

variable {w D₀ L Q P y R F}
omit [Fintype X] [DecidableEq X] in
theorem after_estimate (b : DesignBounds P x y r s k D₀ L Q R F)
    (t : ℕ) (a : w.d ≤ t) :
    deficit w P R F (t+1) + meanGain w P y R F (t+1) ≤ atCut w L Q t := by
  rw [def_gain]
  have l := w.dates
  by_cases e : t+1 = w.T
  · rw [atCut,if_pos e,e]
    nth_rw 1 [w.finish]
    rw [zero_sub]
    exact neg_nonpos.mpr (avg_nn _ (fun _ => cond_nn _ _ _))
  rw [atCut,if_neg e,if_neg (by omega),if_neg (by omega)]
  have u := b.post _ (w.nn (t+1)) (w.after (t+1) (by omega))
  simp only [jobState,if_neg (show ¬ t+1 ≤ w.a by omega),if_neg (show ¬ t+1 ≤ w.d by omega)]
  exact sub_le_comm.mp u

omit [Fintype X] [DecidableEq X] in
theorem not_port (b : DesignBounds P x y r s k D₀ L Q R F)
    (t : ℕ) (_ne : t ≠ w.d) : deficit w P R F (t+1) ≤ atCut w L Q t := by
  by_cases e : w.d ≤ t
  · exact (le_add_of_nonneg_right (meanGain_pos w P y R F _)).trans (after_estimate b t e)
  have v := w.valid
  rw [atCut,if_neg (by omega)]
  by_cases a : t < w.a
  · rw [if_pos a,zero_cut w P R F _ (w.idle (t+1) a)]
  rw [if_neg a,if_pos (by omega)]
  obtain ⟨u,l⟩ := w.live (t+1) (by omega) (by omega)
  have q := b.live _ u l
  simp only [deficit,jobState,if_neg (show ¬ t+1 ≤ w.a by omega),
    if_pos (show t+1 ≤ w.d by omega)]
  exact sub_le_comm.mp q
end DelayedInformation.Blocks

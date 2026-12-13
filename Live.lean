import JobClock

/-! Live information cannot increase between arrival and observation. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ω X Y : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
variable (P : ∀ i, Source (Ω i)) (x : ∀ i, Ω i → X i) (y : ∀ i, Ω i → Y i)
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
variable (g : (∀ i, Ω i) → A) (f : (∀ i, Ω i) → D)
variable {T : ℕ} (τ : Clock ι T)
namespace Clock

variable {Z : ℕ → Type} [∀ t, Fintype (Z t)] [∀ t, DecidableEq (Z t)]
  (S : ∀ t, (∀ i, Ω i) → Z t) {B : ℕ → ℝ}

variable (run : legalBank (τ.input x) (τ.output y) S T B)

def live (i : ι) (t : ℕ) := if t ≤ τ.d i then delta P (complete Ω) (S t) i else 0

theorem live_nn (i : ι) (t : ℕ) : 0 ≤ τ.live P S i t := by
  unfold live
  split
  · exact delta_nn _ _ _ _
  exact le_rfl

include run in
theorem live_cap (i : ι) (t : ℕ) (h : t ≤ τ.d i) :
    τ.live P S i t ≤ if τ.a i < t then H (P i) (x i) else 0 := by
  rw [live,if_pos h]
  refine (delta_le P _ _ (collect (τ.history x y t)) i (fun u v e _ =>
    τ.reads x y S run t (h.trans (τ.valid i).le) u v e)).trans ?_
  rw [collect_delta,cond_of_function _ (τ.history x y t i) (complete Ω i) (fun _ _ e => congrArg (τ.history x y t i) e),sub_zero]
  split
  · rename_i a
    exact (coarsen (P i) (τ.history x y t i) (x i) (by simp [hist_eq,a,not_lt.mpr h])).1
  rename_i a
  rw [sameH _ _ (fun _ => ()) (by simp [hist_eq,a,not_lt.mpr h]),entropy_const]

include run in
theorem live_idle (i : ι) (t : ℕ) (a : t ≤ τ.a i) : τ.live P S i t = 0 := by
  have u := τ.live_cap P x y S run i t (a.trans (τ.dates i).le)
  rw [if_neg (not_lt.mpr a)] at u
  exact le_antisymm u (τ.live_nn P S i t)

include run in
theorem live_fall (i : ι) (t : ℕ) (a : τ.a i < t) (d : t < τ.d i) :
    τ.live P S i (t+1) ≤ τ.live P S i t := by
  have ht := lt_trans d (τ.valid i)
  rw [live,live,if_pos (show t+1 ≤ τ.d i from d),if_pos d.le]
  refine (delta_le P _ _ (S t &ₘ τ.input x t) i ?_).trans ?_
  · intro u v e p
    apply run.2.2.1 t ht u v (congrArg Prod.fst e) (congrArg Prod.snd e)
    funext j
    simp only [output,collect,mask]
    split
    · rename_i eq
      have l : j < i := lt_of_not_ge fun h => (not_le.mpr d) ((τ.sorted h).trans_eq eq.symm)
      have c : u j = v j := (panel_eq _ _ _ _).mp p j (by simp [prior,l])
      rw [c]
    rfl
  unfold input
  rw [fresh_delta P _ _ _ (τ.history x y t) (τ.reads x y S run t ht.le) (τ.free x y t),
    collect_delta]
  have eq : mask (τ.a i) t (x i) = fun _ => none := by funext u; simp [mask,a.ne']
  rw [eq,entropy_const]
  exact add_le_of_nonpos_right (sub_nonpos.mpr (cond_nn _ _ _))

theorem live_sum (t : ℕ) : ∑ i, τ.live P S i t =
    cond (independent P) (S t) (panel (complete Ω) (τ.past t)) := by
  have h := panel_chain P (complete Ω) (S t) univ (by simp)
  rw [cond_of_function _ _ _ (fun u v e => congrArg _ (funext fun i =>
    (panel_eq _ _ _ _).mp e i (mem_univ _))),sub_zero] at h
  have a := panel_chain P (complete Ω) (S t) _ (τ.initial t)
  rw [past,sum_filter] at a
  rw [← sub_sub_cancel (H (independent P) (S t)) (cond _ _ _)]
  rw [past,← a,← h,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases e : t ≤ τ.d i
  · simp [live,e,not_lt.mpr e]
  simp [live,e,not_le.mp e]

#print axioms live_fall
end Clock
end DelayedInformation.Blocks

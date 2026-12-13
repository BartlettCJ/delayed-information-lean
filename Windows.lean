import Portions

/-! Every valid balance splits into feasible windows, without changing
total occupancy or the event-by-event cost. -/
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
variable (k : ι → ℝ) (q : ℕ → ℝ)
variable (nn : ∀ i, 0 ≤ k i) (v : Ledger.Valid T (τ.room P S B) (τ.deposits k) q)

include run in
theorem last_le_live (i : ι) (t : ℕ) (a : τ.a i < t) (d : t ≤ τ.d i) :
    τ.live P S i (τ.d i) ≤ τ.live P S i t := by
  suffices ∀ u, t ≤ u → u ≤ τ.d i → τ.live P S i u ≤ τ.live P S i t from
    this _ d le_rfl
  intro u l h
  induction u, l using Nat.le_induction with
  | base => exact le_rfl
  | succ u b ih => exact (τ.live_fall P x y S run i u (a.trans_le b) h).trans (ih (by omega))

def splitWindow (run : legalBank (τ.input x) (τ.output y) S T B)
    (nn : ∀ i, 0 ≤ k i) (v : Ledger.Valid T (τ.room P S B) (τ.deposits k) q)
    (i : ι) : Window (τ.live P S i (τ.d i)) (H (P i) (x i)) (k i) where
  T := T
  a := τ.a i
  d := τ.d i
  V t := τ.live P S i t + τ.portion k q i t
  dates := τ.dates i
  valid := τ.valid i
  nn t := add_nonneg (τ.live_nn P S i t) (τ.portion_step k q nn v i t).1
  idle t a := by rw [τ.live_idle P x y S run i t a,
    τ.portion_early k q i t (a.trans (τ.dates i).le),zero_add]
  finish := by rw [live,if_neg (not_le.mpr (τ.valid i)),τ.portion_end k q nn v i,zero_add]
  last := by rw [τ.portion_early k q i _ le_rfl,add_zero]
  live t a d := by
    rw [τ.portion_early k q i t d,add_zero]
    exact ⟨τ.last_le_live P x y S run i t a d,by simpa [a] using τ.live_cap P x y S run i t d⟩
  after t d := by
    rw [live,if_neg (not_le.mpr d),zero_add]
    exact τ.portion_max k q nn v i t
  falling t a ne := by
    apply add_le_add
    · rcases lt_or_gt_of_ne ne with d|d
      · exact τ.live_fall P x y S run i t a d
      simp [live,not_le.mpr d,show ¬ t+1 ≤ τ.d i by omega]
    simpa [ne] using (τ.portion_step k q nn v i t).2

include run nn v

theorem sum_width (t : ℕ) (h : t ≤ T) :
    ∑ i, (τ.splitWindow P x y S k q run nn v i).V t = (∑ i, τ.live P S i t) + q t := by
  simp only [splitWindow,sum_add_distrib,τ.portion_sum k q v _ h]

theorem split_fit (nb : ∀ t, 0 ≤ B t) (t : ℕ) (h : t ≤ T) :
    ∑ i, (τ.splitWindow P x y S k q run nn v i).V t ≤ B t := by
  rw [τ.sum_width P x y S run k q nn v t h]
  cases t with
  | zero =>
    simp only [v.start,τ.live_idle P x y S run _ _ (Nat.zero_le _),sum_const_zero,zero_add]
    exact nb _
  | succ t => exact le_sub_iff_add_le'.mp (v.fits t h)
end Clock
end DelayedInformation.Blocks

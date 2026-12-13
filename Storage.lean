import Clearing

/-! The exact storage charge dominates the projected occupancy. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

theorem support_entropy {W Z : Type} [Fintype W] [Fintype Z] [DecidableEq Z]
    (P : Source W) (f : W → Z) :
    H P f ≤ log (reach f) := by
  haveI : Nonempty W := by
    by_contra e
    haveI := not_nonempty_iff.mp e
    have a := P.total
    simp at a
  let s := univ.image f
  let g : W → s := fun w => ⟨f w,mem_image_of_mem f (mem_univ _)⟩
  haveI : Nonempty ↥s := Nonempty.map g inferInstance
  rw [sameH _ _ g (fun _ _ => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)]
  exact (entropy_cap P g).trans_eq (by rw [Fintype.card_coe]; rfl)

theorem rent_storage {W Z : Type} [Fintype W] [Fintype Z] [DecidableEq Z]
    (P : Source W) (f : W → Z) (ceil : Bool) : H P f ≤ rent ceil f := by
  apply (support_entropy P f).trans
  cases ceil
  · exact le_rfl
  rw [rent,if_pos rfl,← div_le_iff₀ log2_pos]
  exact Nat.le_ceil _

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

def room (B : ℕ → ℝ) (t : ℕ) := B (t+1) - ∑ i, τ.live P S i (t+1)

include run in
theorem valid_stock (nb : ∀ t, 0 ≤ B t) :
    Ledger.Valid T (τ.room P S B) (τ.admitted P y S) (τ.stock P y S) := by
  refine ⟨τ.empty_stock P y S _ run.1,τ.empty_stock P y S _ run.2.1,fun t _ => τ.stock_nonneg P y S t,?_,
    τ.paid_nonneg P x y S run⟩
  intro t ht
  rw [room,le_sub_iff_add_le',occupancy]
  apply (cond_le _ _ _).trans
  haveI : Nonempty (∀ i, Ω i) := by
    by_contra e
    haveI := not_nonempty_iff.mp e
    have a := (independent P).total
    simp at a
  exact (rent_storage _ _ false).trans ((rent_bound (S (t+1)) (run.2.2.2 _ ht) false).trans
    (rounding (nb _)).2)

def projected (c h κ a q : ℕ → ℝ) :=
  ∑ t ∈ range T, (c t * (τ.discarded P x S (complete Ω) t + Ledger.cleared a q t) +
    (h t+κ t) * ((∑ i, τ.live P S i (t+1)) + q (t+1)))

include run in
theorem projected_bound (c h κ : ℕ → ℝ) (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t)
    (hk : ∀ t, 0 ≤ κ t) (ceil : Bool) :
    τ.projected P x S c h κ (τ.admitted P y S) (τ.stock P y S) ≤
      machineCost (independent P) (τ.input x) (τ.output y) S T c h κ ceil := by
  apply sum_le_sum
  intro t ht
  rw [occupancy,add_mul,← add_assoc]
  have u : τ.conditioned P y S (t+1) (t+1) ≤ H (independent P) (S (t+1)) := cond_le _ _ _
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (τ.reset_bound P x y S run t (mem_range.mp ht)) (hc t))
    (mul_le_mul_of_nonneg_left u (hh t)))
    (mul_le_mul_of_nonneg_left (u.trans (rent_storage _ _ _)) (hk t))

#print axioms valid_stock
#print axioms projected_bound
end Clock
end DelayedInformation.Blocks

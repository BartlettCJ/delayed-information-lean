import PackFront

/-! Expected entropy at each live target. The missing initial width and
all component deficits telescope to the single terminal deficit. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

namespace Widths
variable {J : Type} [Fintype J] [DecidableEq J]
    {W E : J → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    {r s : J → ℝ} {R S : ℝ} (u : Widths r s R S)
    (x : ∀ i, W i → E i) (m : ∀ i, W i → Reg (r i))
    (read : ∀ i a b, x i a = x i b → m i a = m i b)
variable (P : ∀ i, Source (W i))

def tablesLaw (E : J → Type) [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (s : J → ℝ) :=
  independent (fun i => randomTable (E i) (bits (s i)))

include u in
theorem terminal_cap : H (independent P) (collect m) ≤ R := by
  rw [collect_H]
  apply le_trans _ u.fit
  apply sum_le_sum
  intro i _
  letI : Nonempty (Reg (r i)) := ⟨⟨0,states_pos _⟩⟩
  apply (entropy_cap _ _).trans
  rw [Fintype.card_fin]
  exact (rounding (u.nn i)).2

include read in
theorem packed_entropy (hs : ∀ i, s i = H (P i) (x i)) {v : ℝ} (lo : R ≤ v) (hi : v ≤ S) :
    v - (R-H (independent P) (collect m) + ∑ i, overhead √(variance (P i) (x i))) ≤
      avg (tablesLaw E s) (fun g => H (independent P) (packLive x m u g v)) := by
  let R₀ := fun i => randomTable (E i) (bits (s i))
  let cost := fun i (g : Table (E i) (bits (s i))) =>
    H (P i) (before (x i) (m i) g (width r s R S v i))
  have e (g : Tables E s) : H (independent P) (packLive x m u g v) = ∑ i, cost i (g i) := by
    rw [sameH _ _ _ (pack_eq u x m g lo hi),collect_H]
    rfl
  have eq : avg (tablesLaw E s) (fun g => H (independent P) (packLive x m u g v)) =
      ∑ i, avg (R₀ i) (cost i) := by
    simp only [avg,e,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ =>
      average_coordinate (fun j => (R₀ j).p) (fun j => (R₀ j).total) i (cost i)
  have l (i) := fixed_prefix (P i) (x i) (m i) (u.nn i) (hs i) (read i)
    (u.between lo hi i).1 (u.between lo hi i).2
  rw [eq,collect_H]
  refine le_trans ?_ (sum_le_sum (fun i _ => l i))
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib]
  linarith only [(u.sum_bounds lo hi).1]

#print axioms packed_entropy
end Widths
end DelayedInformation.Blocks

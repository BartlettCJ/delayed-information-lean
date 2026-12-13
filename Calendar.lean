import Programs

/-! The deterministic calendar criterion, with independently chosen
alphabets, functions and sample counts for different jobs. -/
noncomputable section
open Finset
namespace DelayedInformation.Ledger

structure Curve where
  N : ℕ
  pos : 0 < N
  F : ℝ → ℝ
  G : ℝ → ℝ
  L : ℝ
  U : ℝ
  cap : ∀ r, 0 ≤ r → F r ≤ r
  dom : ∀ r, 0 ≤ r → G r ≤ F r
  gap : ∀ r, 0 ≤ r → (G r < F r ↔ L < r ∧ r < U)

/-- A job's curve certificate comes directly from Theorem 9. -/
def deterministic {ι Y : Type} [Fintype ι] [DecidableEq ι]
    {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]
    (P : ∀ i, Source (X i)) (f : (∀ i, X i) → Y) (n : ℕ) (hn : 0 < n) : Curve where
  N := n
  pos := hn
  F := F P f
  G := G P f
  L := ∑ i, H (P i) (part f i)
  U := ∑ i, H (P i) (row f i)
  cap _ hr := by rw [joint_value P f hr]; exact min_le_left _ _
  dom _ hr := separate_le_joint P f hr
  gap _ hr := theorem9 P f hr

variable {I A : Type} [Fintype I] (p : Calendar I A) (j : I → Curve)
variable (rate : A → I → ℝ)

def jointNeed (z : A) (i : I) := (j i).N * (rate z i - (j i).F (rate z i))
def localNeed (z : A) (i : I) := (j i).N * (rate z i - (j i).G (rate z i))
def delta (z : A) (i : I) := (j i).N * ((j i).F (rate z i) - (j i).G (rate z i))

omit [Fintype I] in
theorem needs (hr : ∀ z, p.live z → ∀ i, 0 ≤ rate z i) :
    (∀ z, p.live z → ∀ i, 0 ≤ jointNeed j rate z i) ∧
    (∀ z, p.live z → ∀ i, jointNeed j rate z i ≤ localNeed j rate z i) := by
  exact ⟨fun z h i => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ((j i).cap _ (hr z h i))),
    fun z h i => mul_le_mul_of_nonneg_left (sub_le_sub_left ((j i).dom _ (hr z h i)) _)
      (Nat.cast_nonneg _)⟩

variable {x y : A} {q r : ℕ → ℝ}
variable (hr : ∀ z, p.live z → ∀ i, 0 ≤ rate z i)
    (u : Opt p (jointNeed j rate) x q) (v : Opt p (localNeed j rate) y r)

include hr u v in
theorem calendar_gap_bounds :
    (∑ i, tariff p.T p.c (p.date i) * delta j rate y i) ≤
      total p (localNeed j rate) y r - total p (jointNeed j rate) x q ∧
    total p (localNeed j rate) y r - total p (jointNeed j rate) x q ≤
      ∑ i, p.c (p.date i) * delta j rate x i := by
  have e (z i) : localNeed j rate z i - jointNeed j rate z i = delta j rate z i := by
    unfold localNeed jointNeed delta
    ring
  simpa only [e] using comparison p (needs p j rate hr).1 (needs p j rate hr).2 u v

include hr u v in
theorem theorem10_criterion (pos : ∀ t < p.T, 0 < p.c t) :
    total p (localNeed j rate) y r = total p (jointNeed j rate) x q ↔
      ∃ z s, Opt p (jointNeed j rate) z s ∧
        ∀ i, ¬((j i).L < rate z i ∧ rate z i < (j i).U) := by
  rw [same_optimum p (needs p j rate hr).1 (needs p j rate hr).2 pos u v]
  have e (z) (o : p.live z) (i : I) : jointNeed j rate z i = localNeed j rate z i ↔
      ¬((j i).L < rate z i ∧ rate z i < (j i).U) := by
    have a := hr z o i
    have hn : (0:ℝ) < (j i).N := by exact_mod_cast (j i).pos
    rw [jointNeed,localNeed,mul_right_inj' hn.ne',sub_right_inj,← (j i).gap _ a,not_lt]
    exact ⟨fun h => h.le,fun h => le_antisymm h ((j i).dom _ a)⟩
  constructor
  · rintro ⟨z,s,w,h⟩
    exact ⟨z,s,w,fun i => (e z w.ok.1 i).mp (h i)⟩
  · rintro ⟨z,s,w,h⟩
    exact ⟨z,s,w,fun i => (e z w.ok.1 i).mpr (h i)⟩

#print axioms deterministic
#print axioms calendar_gap_bounds
#print axioms theorem10_criterion
end DelayedInformation.Ledger

import Bank

/-! Finite price sets without imposing an a priori state alphabet. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {W A : Type} [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A]
variable (P : Source W)

abbrev Pattern (W : Type) := W → W → Bool
def fibres (a : W → A) : Pattern W := fun u v => decide (a u = a v)

theorem fibre_entropy (a : W → A) : H P (fibres a) = H P a := by
  apply sameH
  intro u v
  constructor
  · intro h
    simpa [fibres] using congrFun h v
  intro e
  funext w
  simp [fibres,e]

abbrev Receipt (W : Type) [Fintype W] :=
  Pattern W × Pattern W × Pattern W × Fin (Fintype.card W + 1)

def bills (T : ℕ) (c h κ : ℕ → ℝ) (ceil : Bool) (r : Fin T → Receipt W) :=
  ∑ t : Fin T, (c t * (H P (r t).1 - H P (r t).2.1) + h t * H P (r t).2.2.1 +
    κ t * (if ceil then (⌈log ((r t).2.2.2.val)/log 2⌉₊ : ℝ)*log 2
      else log ((r t).2.2.2.val)))

variable {D : Type} [Fintype D] [DecidableEq D] {Z : ℕ → Type}
    [∀ t, Fintype (Z t)] [∀ t, DecidableEq (Z t)]

theorem bill_exists (a : ℕ → W → A) (d : ℕ → W → D) (S : ∀ t, W → Z t)
    (T : ℕ) (c h κ : ℕ → ℝ) (ceil : Bool) :
    machineCost P a d S T c h κ ceil ∈ Set.range (bills P T c h κ ceil) := by
  let r (t : Fin T) : Receipt W :=
    (fibres ((S t &ₘ a t) &ₘ (S (t.val+1) &ₘ d t)),fibres (S (t.val+1) &ₘ d t),
      fibres (S (t.val+1)),⟨reach (S (t.val+1)),Nat.lt_succ_of_le (card_image_le.trans
        (le_of_eq card_univ))⟩)
  refine ⟨r,?_⟩
  unfold machineCost bills
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [r,fibre_entropy,eventLoss,cond,rent]

theorem minimum_bill (T : ℕ) (c h κ : ℕ → ℝ) (ceil : Bool) (s : Set ℝ)
    (e : s.Nonempty) (sub : s ⊆ Set.range (bills P T c h κ ceil)) :
    ∃ z, IsLeast s z := by
  have f := (Set.finite_range (bills P T c h κ ceil)).subset sub
  have u : f.toFinset.Nonempty := by simpa using e
  obtain ⟨z,a,h⟩ := exists_min_image f.toFinset id u
  exact ⟨z,f.mem_toFinset.mp a,fun _ l => h _ (f.mem_toFinset.mpr l)⟩

#print axioms bill_exists
end DelayedInformation.Blocks

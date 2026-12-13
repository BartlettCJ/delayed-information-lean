import HiddenSharing

/-! Theorem 8. Separate encoding with limited access, including a
single encoder observing the whole input and none of the channel noise. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
variable {X : ι → Type} [∀ i, Fintype (X i)]
variable (P : ∀ i, Source (X i)) (f : (∀ i, X i) → Y) (R : Access X)

def visible (n B : ℕ) : Set ℝ :=
  {w | ∃ (d : Allocation ι B) (m : ∀ i, Block n (X i) → Msg d i), observes R m ∧
    H (independent (blocks P n)) (observe n f) -
      cond (independent (blocks P n)) (observe n f) (collect m) = w}

theorem hidden_max (n B : ℕ) (hb : 1 ≤ B) :
    IsGreatest (visible P f R n B) (sSup (visible P f R n B)) := by
  classical
  letI : Finite (Allocation ι B) := finite_alloc _
  let D := Σ d : Allocation ι B, ∀ i, Block n (X i) → Msg d i
  let val := fun m : D => H (independent (blocks P n)) (observe n f) - cond (independent (blocks P n)) (observe n f) (collect m.2)
  have fin : (visible P f R n B).Finite := by
    apply (Set.finite_range val).subset
    rintro _ ⟨d,m,_,rfl⟩
    exact ⟨⟨d,m⟩,rfl⟩
  obtain ⟨d,m,h,_⟩ := earn_zero P f R n B hb
  have ex : (visible P f R n B).Nonempty := ⟨_,d,m,h,rfl⟩
  obtain ⟨w,hw⟩ := ex
  have ne : fin.toFinset.Nonempty := ⟨w,fin.mem_toFinset.mpr hw⟩
  have hz : IsGreatest (visible P f R n B) (fin.toFinset.max' ne) :=
    ⟨fin.mem_toFinset.mp (max'_mem _ ne),fun x h => le_max' _ x (fin.mem_toFinset.mpr h)⟩
  rw [hz.csSup_eq]
  exact hz

def Prediction (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ w : ℝ, IsGreatest (visible P f R n (states (n*r))) w ∧
      n * best (allowed P f R) r - C * √(n:ℝ) ≤ w ∧ w ≤ n * best (allowed P f R) r

variable [∀ i, DecidableEq (X i)]

theorem theorem8 (refl : ∀ i x, R i x x) {r : ℝ} (hr : 0 ≤ r) :
    Prediction P f R r := by
  obtain ⟨C,hc,h⟩ := noisy_lower P f R hr
  refine ⟨C,hc,fun n hn => ?_⟩
  have mx := hidden_max P f R n _ (states_pos (n*r))
  refine ⟨_,mx,?_,?_⟩
  · obtain ⟨d,m,a,e⟩ := h n
    exact e.trans (mx.2 ⟨d,m,a,rfl⟩)
  · obtain ⟨d,m,a,e⟩ := mx.1
    rw [← e]
    exact entropy_converse P f R m refl a hn ((capacity (blocks P n) d m).trans
      (rounding (mul_nonneg (Nat.cast_nonneg n) hr)).2)

theorem theorem8_entropy (refl : ∀ i x, R i x x) {n : ℕ} (hn : 1 ≤ n)
    {M : ι → Type} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
    (m : ∀ i, Block n (X i) → M i) (read : observes R m) :
    H (independent (blocks P n)) (observe n f) -
      cond (independent (blocks P n)) (observe n f) (collect m) ≤
        n * best (allowed P f R) (H (independent (blocks P n)) (collect m) / n) := by
  apply entropy_converse P f R m refl read hn
  rw [mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)]

theorem theorem8_joint {Ω A : Type} [Fintype Ω] [DecidableEq Ω]
    (Q : Source Ω) (x : Ω → A) (y : Ω → Y) {r : ℝ} (hr : 0 ≤ r) :
    Prediction (X:=fun _ : Unit => Ω) (fun _ => Q) (fun z => y (z ()))
      (fun _ a b => x a = x b) r :=
  theorem8 (X:=fun _ : Unit => Ω) (fun _ => Q) (fun z => y (z ()))
    (fun _ a b => x a = x b) (fun _ _ => rfl) hr

#print axioms theorem8
#print axioms theorem8_entropy
#print axioms theorem8_joint
end DelayedInformation.Blocks

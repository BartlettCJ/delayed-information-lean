import Nested

/-! Combine a family of summaries with two independent hash tables. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω X Y D : Type} [Fintype Ω] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype D] [DecidableEq D]

variable (P : Source Ω) (x : Ω → X) (y : Ω → Y)
    (W : Source D) {r s k : ℝ} (m : Ω × D → Reg r)

def Codes (r s k D₀ L Q : ℝ) :=
  ∃ (A : Type) (_ : Fintype A) (R : Source A) (f : A → Nested x r s k),
    DesignBounds P x y r s k D₀ L Q R f

theorem recode_cond {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (a : Ω → A) (b : Ω → B) (e : ∀ z v, a z = a v ↔ b z = b v) :
    cond P a y = cond P b y := by
  unfold cond
  rw [sameH P (a &ₘ y) (b &ₘ y) (by simp [pair,e])]

omit [DecidableEq D] in
theorem mix_avg {G J : Type} [Fintype G] [Fintype J] (R : Source G) (S : Source J)
    (f : G × J × D → ℝ) :
    avg (cross R (cross S W)) f =
    avg R (fun g => avg S (fun j => avg W (fun d => f (g,j,d)))) := by
  simp only [avg,cross,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem lift_design (rs : r ≤ s) (ks : k ≤ s)
    (read : ∀ a b : Ω × D, x a.1 = x b.1 → a.2 = b.2 → m a = m b)
    {D₀ L Q : ℝ}
    (live : ∀ v, r ≤ v → ∀ hv : v ≤ s, v-L ≤
      avg (randomTable X (bits s)) (fun g => cond (cross P W)
        (liveState (firstY x) m ((Nat.sub_le (bits v) (bits r)).trans (bits_mono hv)) g) Prod.snd))
    (gain : r-k-D₀ ≤ cond (cross P W) m Prod.snd -
      cond (cross P W) m (firstY y &ₘ Prod.snd))
    (post : ∀ v, 0 ≤ v → ∀ hv : v ≤ k, v-Q ≤
      avg (randomTable (Reg r) (bits s)) (fun j => cond (cross P W)
        (afterState m (bits_mono (hv.trans ks)) j) (firstY y &ₘ Prod.snd))) :
    Codes P x y r s k D₀ L Q := by
  let R := randomTable X (bits s)
  let S := randomTable (Reg r) (bits s)
  let a := fun d z => m (z,d)
  let f := fun t : Table X (bits s) × Table (Reg r) (bits s) × D =>
    nest x (a t.2.2) t.1 t.2.1 rs ks (fun z w h => read (z,_) (w,_) h rfl)
  refine ⟨_,inferInstance,cross R (cross S W),f,?_,?_,?_⟩
  · intro v lo hi
    apply (live v lo hi).trans_eq
    rw [mix_avg]
    apply congrArg (avg R)
    funext g
    rw [with_seed_entropy]
    symm
    apply Eq.trans _ (avg_const S _)
    apply congrArg (avg S)
    funext j
    apply congrArg (avg W)
    funext d
    apply sameH
    intro z w
    simp only [liveState,pair,Prod.mk.injEq]
    exact before_eq x (a d) g lo hi z w
  · apply gain.trans_eq
    rw [mix_avg,with_seed_entropy,with_seed_cond,← avg_sub]
    symm
    apply Eq.trans _ (avg_const R _)
    apply congrArg (avg R)
    funext g
    apply Eq.trans _ (avg_const S _)
    apply congrArg (avg S)
    funext j
    apply congrArg (avg W)
    funext d
    exact congrArg₂ (· - ·) (sameH P _ _ (endpoint_eq x (a d) g rs))
      (recode_cond P y _ _ (endpoint_eq x (a d) g rs))
  · intro v lo hi
    apply (post v lo hi).trans_eq
    rw [mix_avg]
    symm
    apply Eq.trans _ (avg_const R _)
    apply congrArg (avg R)
    funext g
    apply congrArg (avg S)
    funext j
    rw [with_seed_cond]
    apply congrArg (avg W)
    funext d
    exact recode_cond P y _ _ (after_eq (a d) j (hi.trans ks))

#print axioms lift_design
end DelayedInformation.Blocks

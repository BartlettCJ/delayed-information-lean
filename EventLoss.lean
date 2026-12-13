import JobPath

/-! The local reset charge is the conditional entropy of the consumed
state and arrival given the new state and the disappearing port. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] {x : Ω → X} {r s k : ℝ}

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable (P : Source Ω)

def eventLoss (old : Ω → A) (next : Ω → B) (input : Ω → X) (port : Ω → Y) :=
  cond P (old &ₘ input) (next &ₘ port)

theorem loss_identity (old : Ω → A) (next : Ω → B) (input : Ω → X) (port : Ω → Y)
    (h : updates old next input port) :
    eventLoss P old next input port = cond P (old &ₘ input) port - cond P next port := by
  have e : cond P next ((old &ₘ input) &ₘ port) = 0 := by
    apply cond_of_function
    intro z w e
    simp only [pair,Prod.mk.injEq] at e
    exact h z w e.1.1 e.1.2 e.2
  have g := swap_cond P next (old &ₘ input) port
  rw [e] at g
  unfold eventLoss
  linarith only [g]

variable (y : Ω → Y) (w : Window r s k) (f : Nested x r s k)

def resetAt (t : ℕ) :=
  eventLoss P (jobState w f t) (jobState w f (t+1)) (mask w.a t x) (mask w.d t y)

def chargeAt (t : ℕ) := H P (jobState w f t) - cond P (jobState w f t) y

theorem reset_formula (hs : s = H P x) (t : ℕ) :
    resetAt P y w f t = H P (jobState w f t) + (if t = w.a then s else 0) -
      H P (jobState w f (t+1)) -
        (if t = w.d then chargeAt P y w f t - chargeAt P y w f (t+1) else 0) := by
  rw [resetAt,loss_identity _ _ _ _ _ (path_causal w f y t)]
  have a := w.dates
  by_cases h : t = w.d
  · subst t
    have e (z) : mask w.a w.d x z = none := if_neg (by omega)
    have eq (z v) : mask w.d w.d y z = mask w.d w.d y v ↔ y z = y v := by simp [mask]
    rw [cond_equiv _ _ y eq,cond_equiv _ _ y eq,
      recode_cond P y _ (jobState w f w.d) (by simp [pair,e]),if_neg (by omega),if_pos rfl]
    unfold chargeAt
    ring
  have e : mask w.d t y = fun _ => none := by funext z; simp [mask,h]
  rw [e,cond_const,cond_const,if_neg h,sub_zero]
  by_cases u : t = w.a
  · subst t
    rw [if_pos rfl,path_idle w f P _ (w.idle _ le_rfl),zero_add]
    congr 1
    apply Eq.trans _ hs.symm
    exact sameH _ _ _ (by simp [pair,jobState,mask])
  rw [if_neg u,add_zero]
  congr 1
  exact sameH _ _ _ (by simp [pair,mask,u])

omit [Fintype X] [DecidableEq X] in
theorem last_live : chargeAt P y w f w.d =
    H P (f.live r) - cond P (f.live r) y := by
  have h (v : ℝ) : v = r → H P (f.live v) - cond P (f.live v) y =
      H P (f.live r) - cond P (f.live r) y := by rintro rfl; rfl
  rw [chargeAt,jobState,if_neg (not_le.mpr w.dates),if_pos le_rfl]
  exact h _ w.last

#print axioms reset_formula
end DelayedInformation.Blocks

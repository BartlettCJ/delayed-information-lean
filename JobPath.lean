import KernelDesign
import Prices

/-! Events are indexed from zero. Cut t is immediately before event t.
An observation can be the last event. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

structure Window (r s k : ℝ) where
  T : ℕ
  a : ℕ
  d : ℕ
  V : ℕ → ℝ
  dates : a < d
  valid : d < T
  nn : ∀ t, 0 ≤ V t
  idle : ∀ t, t ≤ a → V t = 0
  finish : V T = 0
  last : V d = r
  live : ∀ t, a < t → t ≤ d → r ≤ V t ∧ V t ≤ s
  after : ∀ t, d < t → V t ≤ k
  falling : ∀ t, a < t → t ≠ d → V (t+1) ≤ V t

variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] {x : Ω → X} {r s k : ℝ}

def mask {A : Type} (a t : ℕ) (x : Ω → A) (w : Ω) : Option A :=
  if t = a then some (x w) else none

def updates {A B : Type} (old : Ω → A) (next : Ω → B) (input : Ω → X) (port : Ω → Y) :=
  ∀ z w, old z = old w → input z = input w → port z = port w → next z = next w

variable (w : Window r s k) (f : Nested x r s k)

def jobState (t : ℕ) : Ω → Reg (w.V t) :=
  if t ≤ w.a then fun _ => ⟨0,states_pos _⟩
  else if t ≤ w.d then f.live (w.V t) else f.after (w.V t)

omit [Fintype Ω] [Fintype X] [DecidableEq X] in
theorem path_arrival {t : ℕ} (e : t = w.a) (z u : Ω) (a : x z = x u) :
    jobState w f (t+1) z = jobState w f (t+1) u := by
  subst t
  have h : w.a+1 ≤ w.d := w.dates
  rw [jobState,if_neg (by omega),if_pos h]
  exact f.read _ (w.live _ (by omega) h).1 (w.live _ (by omega) h).2 z u a

omit [Fintype Ω] [Fintype X] [DecidableEq X] in
theorem path_shrink {t : ℕ} (e : t ≠ w.a) (z u : Ω) (h : jobState w f t z = jobState w f t u) :
    jobState w f (t+1) z = jobState w f (t+1) u := by
  by_cases ht : t ≤ w.a
  · rw [jobState,if_pos (by omega)]
  have at' := w.dates
  simp only [jobState,if_neg ht,if_neg (show ¬ t+1 ≤ w.a by omega)] at h ⊢
  rcases lt_trichotomy t w.d with l|hd|l
  · rw [if_pos l.le] at h
    rw [if_pos (show t+1 ≤ w.d from l)]
    exact f.trim _ _ (w.live _ (by omega) l).1 (w.falling t (by omega) l.ne)
      (w.live _ (by omega) l.le).2 z u h
  · subst t
    rw [if_pos le_rfl] at h
    rw [if_neg (by omega)]
    have a : f.live r z = f.live r u := by
      have p (v : ℝ) : v = r → f.live v z = f.live v u → f.live r z = f.live r u := by
        rintro rfl; exact id
      exact p _ w.last h
    exact f.atPort _ (w.after _ (by omega)) z u a
  · rw [if_neg (not_le.mpr l)] at h
    rw [if_neg (by omega)]
    exact f.later _ _ (w.falling t (by omega) l.ne') (w.after t l) z u h

omit [Fintype Ω] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem path_causal (y : Ω → Y) (t : ℕ) :
    updates (jobState w f t) (jobState w f (t+1)) (mask w.a t x) (mask w.d t y) := by
  intro z u h a _
  by_cases e : t = w.a
  · exact path_arrival w f e z u (by simpa [mask,e] using a)
  exact path_shrink w f e z u h

variable (P : Source Ω) (y : Ω → Y)

omit [Fintype X] [DecidableEq X] in
theorem path_idle (t : ℕ) (h : w.V t = 0) : H P (jobState w f t) = 0 := by
  have one : states (w.V t) = 1 := by simp [h,states,bits]
  have e (z u) : jobState w f t z = jobState w f t u := by
    apply Fin.ext
    have a := (jobState w f t z).isLt
    have b := (jobState w f t u).isLt
    omega
  rw [sameH P (jobState w f t) (fun _ => ()) (fun z u => iff_of_true (e z u) rfl),entropy_const]

omit [Fintype X] [DecidableEq X] in
theorem path_bound (t : ℕ) : H P (jobState w f t) ≤ w.V t := by
  letI : Nonempty (Reg (w.V t)) := ⟨⟨0,states_pos _⟩⟩
  apply (entropy_cap _ _).trans
  rw [Fintype.card_fin]
  exact (rounding (w.nn t)).2

#print axioms path_causal
end DelayedInformation.Blocks

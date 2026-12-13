import TerminalBound

/-! When each update is invertible with the open observation, storing
errors as they become available achieves the terminal bound. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω E Y A M D : Type} [Fintype Ω] [Fintype E] [DecidableEq E]
variable [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
variable [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq M]
variable {W : Source Ω} {P : Source E} (X : Coordinate W P)

omit [DecidableEq E] in
theorem read_H (g : E → M) : H W (g ∘ X.read) = H P g := by
  have h := factor_entropy X (fun _ => ()) g (fun _ _ => rfl)
  have a := cond_const W (g ∘ X.read) ()
  rw [cond] at a
  unfold finer at h
  linarith only [a,h]

theorem read_cond (g : E → M) : cond W X.read (g ∘ X.read) = cond P id g := by
  have h := read_H X (id &ₘ g)
  change H W (X.read &ₘ g ∘ X.read) = _ at h
  rw [cond,h,read_H,cond]

def causal (s : ℕ → Ω → A) (p : ℕ → Ω → D) (T : ℕ) (m : Ω → M) : Prop :=
  (∀ t < T, ∀ x z, s t x = s t z → p t x = p t z → s (t+1) x = s (t+1) z) ∧
  (∀ x z, s T x = s T z → p T x = p T z → m x = m z)

structure Route (X : Coordinate W P) (y : Ω → Y) (p : ℕ → Ω → D)
    (T : ℕ) (s : ℕ → Ω → A) : Prop where
  ports : ∀ t, ∀ x z, y x = y z → p t x = p t z
  read : ∀ x z, s 0 x = s 0 z → y x = y z → X.read x = X.read z
  fix : ∀ w v, y (X.put w v) = y w
  forward : causal s p T X.read
  back : ∀ t < T, ∀ x z, s (t+1) x = s (t+1) z → p t x = p t z → s t x = s t z
  recover : ∀ x z, X.read x = X.read z → p T x = p T z → s T x = s T z

variable {s : ℕ → Ω → A} {p : ℕ → Ω → D} {T : ℕ} {y : Ω → Y}

omit [DecidableEq E] [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D]
    [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M] in
theorem encodes (h : Route X y p T s) (g : E → M) : causal s p T (g ∘ X.read) :=
  ⟨h.forward.1,fun x z a b => congrArg g (h.forward.2 x z a b)⟩

omit [Fintype Y] [DecidableEq Y] in
theorem last_upper (h : Route X y p T s) (g : E → M) (z : ℝ) :
    through W s p T (g ∘ X.read) + z * H W (g ∘ X.read) ≤
      z * H P id + (1-z) * (H P id - H P g) := by
  have early0 : early W s p T = 0 := by
    apply sum_eq_zero
    intro t ht
    apply cond_of_function
    intro x u e
    exact h.back t (mem_range.mp ht) x u (congrArg Prod.fst e) (congrArg Prod.snd e)
  let m := g ∘ X.read
  have b := output_le W (s T) (X.read &ₘ p T) (m &ₘ p T) (fun x u e =>
    h.recover x u (congrArg Prod.fst e) (congrArg Prod.snd e))
  rw [chain,cond_of_function W (p T) (m &ₘ p T) (fun _ _ e => congrArg Prod.snd e),zero_add] at b
  have u := b.trans (cond_refine W X.read m (p T &ₘ m &ₘ p T)
    (fun _ _ e => congrArg Prod.fst (congrArg Prod.snd e)))
  unfold m at u
  rw [read_cond] at u
  have eq := mutual_symm P id g
  rw [cond_of_function P g id (fun _ _ e => congrArg g e)] at eq
  rw [through,early0,read_H]
  linarith only [u,eq]

#print axioms last_upper
end DelayedInformation.Blocks

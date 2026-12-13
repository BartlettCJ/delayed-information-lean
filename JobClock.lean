import FreshInputs

/-! A common calendar. A cut with index t follows events 0 through t-1. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

structure Clock (ι : Type) [LinearOrder ι] (T : ℕ) where
  a : ι → ℕ
  d : ι → ℕ
  dates : ∀ i, a i < d i
  valid : ∀ i, d i < T
  sorted : Monotone d

variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ω X Y : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
variable (P : ∀ i, Source (Ω i)) (x : ∀ i, Ω i → X i) (y : ∀ i, Ω i → Y i)
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
variable (g : (∀ i, Ω i) → A) (f : (∀ i, Ω i) → D)
variable {T : ℕ} (τ : Clock ι T)
namespace Clock

def input (t : ℕ) := collect fun i => mask (τ.a i) t (x i)
def output (t : ℕ) := collect fun i => mask (τ.d i) t (y i)
def history (t : ℕ) (i : ι) (u : Ω i) :=
  (if τ.a i < t then some (x i u) else none, if τ.d i < t then some (y i u) else none)
def past (t : ℕ) := univ.filter fun i => τ.d i < t

@[simp] theorem past_iff (t : ℕ) (i : ι) : i ∈ τ.past t ↔ τ.d i < t := by simp [past]

theorem initial (t : ℕ) : ∀ i ∈ τ.past t, ∀ j, j < i → j ∈ τ.past t := by
  simp only [past_iff]
  exact fun _ h _ e => lt_of_le_of_lt (τ.sorted e.le) h

omit [Fintype ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] in
theorem hist_eq (t : ℕ) (i : ι) (u v : Ω i) :
    τ.history x y t i u = τ.history x y t i v ↔
      (τ.a i < t → x i u = x i v) ∧ (τ.d i < t → y i u = y i v) := by
  unfold history
  split_ifs <;> simp_all

omit [Fintype ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] in
theorem free (t : ℕ) (i : ι) : (∀ u v, mask (τ.a i) t (x i) u = mask (τ.a i) t (x i) v) ∨
    (∀ u v, τ.history x y t i u = τ.history x y t i v) := by
  by_cases e : t = τ.a i
  · have h := τ.dates i
    right
    intro u v
    rw [hist_eq]
    exact ⟨fun a => by omega,fun a => by omega⟩
  exact Or.inl (by simp [mask,e])

variable {Z : ℕ → Type} [∀ t, Fintype (Z t)] [∀ t, DecidableEq (Z t)]
  (S : ∀ t, (∀ i, Ω i) → Z t) {B : ℕ → ℝ}

omit [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] [∀ t, Fintype (Z t)] in
theorem reads (run : legalBank (τ.input x) (τ.output y) S T B) (t : ℕ) (ht : t ≤ T) :
    ∀ u v, collect (τ.history x y t) u = collect (τ.history x y t) v → S t u = S t v := by
  induction t with
  | zero => exact fun u v _ => run.1 u v
  | succ t ih =>
    intro u v e
    have l (i) := (τ.hist_eq x y _ _ _ _).mp (congrFun e i)
    apply run.2.2.1 t ht u v
    · apply ih (by omega)
      funext i
      rw [collect,collect,hist_eq]
      exact ⟨fun a => (l i).1 (by omega),fun a => (l i).2 (by omega)⟩
    · funext i
      simp only [input,collect,mask]
      split
      · exact congrArg some ((l i).1 (by omega))
      rfl
    funext i
    simp only [output,collect,mask]
    split
    · exact congrArg some ((l i).2 (by omega))
    rfl

omit [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] [∀ t, Fintype (Z t)] in
theorem pre_visible (run : legalBank (τ.input x) (τ.output y) S T B) (i : ι)
    (u : ∀ i, Ω i) (v z : Ω i) (e : x i v = x i z) :
    S (τ.d i) (Function.update u i v) = S (τ.d i) (Function.update u i z) := by
  apply τ.reads x y S run _ (τ.valid i).le
  funext j
  by_cases a : j = i
  · subst j
    simp [collect,hist_eq,e]
  simp [collect,a]

end Clock
end DelayedInformation.Blocks

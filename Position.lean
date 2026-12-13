import CoordinateKernel
import Operational

/-! Each encoder sees only its own sample block. A local equivalence
relation can also hide private observation noise in the underlying law. -/
noncomputable section
open Finset
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
variable {X U M : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

abbrev Access (X : ι → Type) := ∀ i, X i → X i → Prop
def blind (R : Access X) (K : Family X U) : Prop :=
  ∀ i x z, R i x z → K i x = K i z

variable (P : ∀ i, Source (X i)) (f : (∀ i, X i) → Y) (R : Access X)
def allowed : Set Point :=
  {p | ∃ (V : ι → Type) (_ : ∀ i, Fintype (V i)) (K : Family X V),
    legal K ∧ blind R K ∧ pt (independent P) f (together K) = p}

variable {n : ℕ} (m : ∀ i, Block n (X i) → M i)
def observes : Prop := ∀ i x z, (∀ j, R i (x j) (z j)) → m i x = m i z

def expose (s : Finset (Fin n)) (i : ι) (x : Block n (X i)) :=
  (m i x,fun j => if j ∈ s then some (x j) else none)

def letters (n : ℕ) (k : Fin n) (w : ArrayX n X) := letter n w k

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
theorem expose_eq (s : Finset (Fin n)) (w z : ArrayX n X) :
    collect (expose m s) w = collect (expose m s) z ↔
      (collect m &ₘ seen (letters n) s id) w = (collect m &ₘ seen (letters n) s id) z := by
  simp only [pair,Prod.mk.injEq,seen_eq,id_eq]
  simp only [letters,letter,funext_iff,collect,expose,Prod.mk.injEq,forall_and]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨h,fun k hk i => by simpa [hk] using e i k⟩
  · rintro ⟨h,e⟩
    refine ⟨h,fun i k => ?_⟩
    by_cases hk : k ∈ s
    · simp [hk,e k hk i]
    simp [hk]

theorem position_point (refl : ∀ i x, R i x x) (read : observes R m)
    (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s) :
    pt (independent P) f (atKernel (atTime P n k) (collect (expose m s))) ∈ allowed P f R := by
  let V := fun i => M i × (Fin n → Option (X i))
  let g := fun i (x : X i) (z : Block n (X i)) => expose m s i (Function.update z k x)
  let K : Family X V := fun i x => mass (blocks P n i) (g i x)
  have l : legal K := fun i x => ⟨mass_nonneg _ _,mass_total _ _⟩
  have b : blind R K := by
    intro i x z e
    have a : g i x = g i z := by
      funext w
      apply Prod.ext
      · apply read
        intro j
        by_cases h : j = k
        · subst j; simpa using e
        simp only [Function.update_of_ne h]
        exact refl _ _
      · funext j
        by_cases h : j = k
        · subst j; simp [g,expose,hk]
        simp [g,expose,Function.update_of_ne h]
    unfold K
    rw [a]
  refine ⟨V,inferInstance,K,l,b,?_⟩
  apply congrArg (pt (independent P) f)
  funext x v
  have eq : (fun w => collect (expose m s) ((atTime P n k).put w x)) =
      collect (fun i => g i (x i)) := by
    funext w i
    apply congrArg (expose m s i)
    funext j
    by_cases e : j = k
    · subst j; simp [atTime,transposeX]
    simp [atTime,transposeX,Function.update_of_ne e]
  rw [atKernel,eq,drawn_mass (blocks P n) g x v]
  rfl

variable (s : Finset (Fin n))

theorem position_bounds (k : Fin n) (hk : k ∉ s) :
    let W := independent (blocks P n)
    let p := pt (independent P) f (atKernel (atTime P n k) (collect (expose m s)))
    let d := fun (a : Finset (Fin n)) => cond W (collect m) (seen (letters n) a id)
    let e := fun (a : Finset (Fin n)) => cond W (collect m) (seen (letters n) a f)
    d s - d (insert k s) = p.1 ∧ e s - e (insert k s) ≤ p.2 := by
  let C := atTime P n k
  let W := independent (blocks P n)
  let B := seen (letters (X:=X) n) s id
  let E := seen (letters (X:=X) n) s f
  have fix {A : Type} (a : (∀ i, X i) → A) (w) (v) :
      seen (letters n) s a (C.put w v) = seen (letters n) s a w := by
    rw [seen_eq]
    exact fun j hj => congrArg a (off_time P n j k (fun e => hk (e ▸ hj)) w v)
  have e : letters n k = C.read := rfl
  dsimp only [pt]
  rw [seen_step C _ _ _ _ _ e,increment C _ _ _ (fix id),at_rate,
      seen_step C _ _ _ _ _ e,increment C _ _ _ (fix f),at_value]
  constructor
  · rw [cond_equiv (W:=W) C.read (collect (expose m s)) (collect m &ₘ B) (expose_eq m s)]
    rfl
  · apply sub_le_sub_left
    apply cond_refine
    intro x z h
    have a := (expose_eq m s x z).mp h
    simp only [pair,Prod.mk.injEq,seen_eq,id_eq] at a ⊢
    exact ⟨a.1,fun j hj => congrArg f (a.2 j hj)⟩

#print axioms position_bounds
end DelayedInformation.Blocks

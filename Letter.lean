import Auxiliary
import Panels
import Spectrum

/-! Resample one letter in one block of an arbitrary ambient system. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω X Y W M : Type} [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype W] [Fintype M] [DecidableEq M]
    {P : Source Ω} {R : Source W} {n : ℕ} (C : Coordinate R (iid P n))
    (pp : ∀ u a b, C.put (C.put u a) b = C.put u b)
    (x : Ω → X) (y : Ω → Y) (g : W → M)

def sampleAt (pp : ∀ u a b, C.put (C.put u a) b = C.put u b) (k : Fin n) :
    Coordinate R P where
  read w := C.read w k
  put w v := C.put w (Function.update (C.read w) k v)
  read_put w v := by rw [C.read_put,Function.update_self]
  average h := by
    rw [← C.average h,← C.average (fun w =>
      ∑ v, P.p v * h (C.put w (Function.update (C.read w) k v)))]
    apply sum_congr rfl
    intro u _
    simp only [C.read_put,pp]
    exact congrArg (R.p u * ·) (fresh (fun _ : Fin n => P) k (fun z => h (C.put u z)))

def sampleView (k : Fin n) (w : W) := C.read w k

omit [DecidableEq Ω] [Fintype Y] [DecidableEq Y] in
theorem other_letters (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s) (u v) :
    seen (sampleView C) s y ((sampleAt C pp k).put u v) = seen (sampleView C) s y u := by
  rw [seen_eq]
  intro j hj
  have h : j ≠ k := fun e => hk (e ▸ hj)
  simp [sampleView,sampleAt,C.read_put,h]

include pp in
omit [Fintype X] [DecidableEq X] in
theorem sample_step (read : ∀ u v w, repeatMap x n v = repeatMap x n w →
    g (C.put u v) = g (C.put u w))
    (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s) :
    let d := fun s => cond R g (seen (sampleView C) s id)
    let e := fun s => cond R g (seen (sampleView C) s y)
    ∃ p ∈ channels P x y, d s - d (insert k s) = p.1 ∧ e s - e (insert k s) ≤ p.2 := by
  let B := seen (sampleView C) s id
  let L := sampleAt C pp k
  let A := g &ₘ B
  have bl (v w) (a : x v = x w) : atKernel L A v = atKernel L A w := by
    have eq : (fun u => A (L.put u v)) = (fun u => A (L.put u w)) := by
      funext u
      apply Prod.ext
      · apply read
        funext j
        by_cases e : j = k
        · subst j; simpa [repeatMap] using a
        simp [repeatMap,e]
      exact (other_letters C pp id s k hk u v).trans (other_letters C pp id s k hk u w).symm
    unfold atKernel
    rw [eq]
  refine ⟨_,⟨_,_,_,at_legal L A,bl,rfl⟩,?_⟩
  have f : sampleView C k = L.read := rfl
  dsimp only [pt]
  rw [seen_step L _ _ _ _ _ f,increment L _ _ _ (other_letters C pp id s k hk),at_rate,
    seen_step L _ _ _ _ _ f,increment L _ _ _ (other_letters C pp y s k hk),at_value]
  refine ⟨rfl,sub_le_sub_left ?_ _⟩
  apply cond_refine
  intro u v h
  simp only [A,B,pair,Prod.mk.injEq,seen_eq,id_eq] at h ⊢
  exact ⟨h.1,fun j hj => congrArg y (h.2 j hj)⟩

#print axioms sample_step
end DelayedInformation.Blocks

import Market

/-! Translate nested codes into a candidate for the separate minimum. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ω X Y : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
variable (P : ∀ i, Source (Ω i)) (x : ∀ i, Ω i → X i) (y : ∀ i, Ω i → Y i)
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
variable (g : (∀ i, Ω i) → A) (f : (∀ i, Ω i) → D)
variable {T : ℕ} (τ : Clock ι T)
variable (n : ι → ℕ) (c h κ B : ℕ → ℝ)

namespace Clock
def sampled (m : ℕ) (sep ceil : Bool) :=
  τ.prices (sampleLaws P (fun i => m*n i)) (copies x (fun i => m*n i))
    (copies y (fun i => m*n i)) c h κ (fun t => m*B t) sep ceil

variable {r s k : ι → ℝ} (w : ∀ i, Window (r i) (s i) (k i))
omit [∀ i, DecidableEq (Ω i)] in
theorem nested_price (dates : ∀ i, (w i).a = τ.a i ∧ (w i).d = τ.d i)
    (g : ∀ i, Nested (x i) (r i) (s i) (k i))
    (ok : legalBank (arrivals x w) (ports y w) (bank x w g) T B) (ceil : Bool) :
    machineCost (independent P) (arrivals x w) (ports y w) (bank x w g) T c h κ ceil ∈
      τ.prices P x y c h κ B true ceil := by
  have a : τ.input x = arrivals x w := by
    funext t u i
    simp only [input,arrivals,collect,(dates _).1]
  have d : τ.output y = ports y w := by
    funext t u i
    simp only [output,ports,collect,(dates _).2]
  refine ⟨_,inferInstance,inferInstance,bank x w g,by rw [a,d]; exact ok,?_,by rw [a,d]⟩
  refine fun _ => ⟨fun i t => Reg ((w i).V t),inferInstance,
    fun i t => jobState (w i) (g i) t,?_,fun _ _ _ _ => funext_iff⟩
  intro i t _
  rw [← (dates i).1,← (dates i).2]
  exact path_causal _ _ _ _
end Clock

section
variable {W E F V : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] [Fintype V] [DecidableEq V]
theorem admissible_rate (R : Source W) (a : W → E) (b : W → F) (K : W → V → ℝ)
    (st : Stoch K) (read : ∀ u v, a u = a v → K u = K v) :
    rate R K ≤ H R a ∧ rate R K - value R b K ≤ H R a := by
  have e := (dataProcessing R a K st).2.mpr read
  have l := e.symm.le.trans (saturation R a K st).1
  obtain ⟨D,_,_,Q,f,_,h⟩ := lemma2 R K st
  have u := cond_le (cross R Q) (firstY b) (simulated f)
  rw [simulated_cond R Q K f h.law] at u
  have r := factor_entropy (leftDraw R Q) (fun _ => ()) b (fun _ _ => rfl)
  rw [entropy_const,add_zero] at r
  have c : H (cross R Q) (firstY b) = H R b :=
    (sameH _ _ _ (by simp [firstY,finer,leftDraw,pair])).trans r
  rw [c] at u
  exact ⟨l,(sub_le_self _ (sub_nonneg.mpr u)).trans l⟩
end
end DelayedInformation.Blocks

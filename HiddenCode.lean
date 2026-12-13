import PrivateNoise

/-! Product codes whose messages respect the accessible input at every
length. Keeping a witness lets us concatenate without revealing noise. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
variable {X : ι → Type} [∀ i, Fintype (X i)]
variable (P : ∀ i, Source (X i)) (y : (∀ i, X i) → Y) (R : Access X)

def Earn (n B : ℕ) (w : ℝ) : Prop :=
  ∃ (d : Allocation ι B) (m : ∀ i, Block n (X i) → Msg d i), observes R m ∧
    w ≤ H (independent (blocks P n)) (observe n y) -
      cond (independent (blocks P n)) (observe n y) (collect m)

def HiddenAch (p : Point) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, Earn P y R n (states (n*p.1)) (n*p.2-C*√(n:ℝ))

theorem earn_zero (n B : ℕ) (hb : 1 ≤ B) : Earn P y R n B 0 :=
  ⟨emptyAlloc ι hb,fun _ _ => ⟨0,Nat.one_pos⟩,fun _ _ _ _ => rfl,sub_nonneg.mpr (cond_le _ _ _)⟩

section
variable {P y R} {n m A B C : ℕ} {u v : ℝ}

theorem Earn.weaken (h : Earn P y R n A v) (le : u ≤ v) : Earn P y R n A u := by
  obtain ⟨d,a,oa,ea⟩ := h
  exact ⟨d,a,oa,le.trans ea⟩

theorem Earn.concat (ha : Earn P y R n A u) (hb : Earn P y R m B v) (hc : A*B ≤ C) :
    Earn P y R (n+m) C (u+v) := by
  obtain ⟨d,a,oa,ea⟩ := ha
  obtain ⟨e,b,ob,eb⟩ := hb
  let g : Allocation ι C := ⟨fun i => d.size i * e.size i,fun i => mul_pos (d.pos i) (e.pos i),
    by rw [prod_mul_distrib]; exact (Nat.mul_le_mul d.fits e.fits).trans hc⟩
  let h := fun i (x : Block (n+m) (X i)) => finProdFinEquiv
    (a i ((Fin.appendEquiv n m).symm x).1,b i ((Fin.appendEquiv n m).symm x).2)
  let j := fun x => (collect a (halves n m X x).1,collect b (halves n m X x).2)
  have eq (x z) : collect h x = collect h z ↔ j x = j z := by
    simp only [funext_iff,collect,h,Equiv.apply_eq_iff_eq,Prod.mk.injEq,j,halves,
      Equiv.coe_fn_mk,forall_and]
  refine ⟨g,h,?_,?_⟩
  · intro i x z he
    exact congrArg finProdFinEquiv (Prod.ext
      (oa i _ _ (fun j => he (Fin.castAdd m j)))
      (ob i _ _ (fun j => he (Fin.natAdd n j))))
  have u : cond (independent (blocks P (n+m))) (observe (n+m) y) (collect h) =
      cond (independent (blocks P n)) (observe n y) (collect a) +
      cond (independent (blocks P m)) (observe m y) (collect b) :=
    (cond_equiv _ _ j eq).trans (halves_gain P y (collect a) (collect b))
  rw [u,output_entropy,Nat.cast_add]
  rw [output_entropy] at ea eb
  linarith only [ea,eb]

end

variable [∀ i, DecidableEq (X i)] {U : ι → Type}
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] (K : Family X U)

theorem hidden_point (hk : legal K) (bl : blind R K) :
    HiddenAch P y R (∑ i, rate (P i) (K i),value (independent P) y (together K)) := by
  let c := fun i => 5*log 2 + spread (P i) (K i)
  have pos (i) : 0 ≤ c i := by have := log2_pos; unfold c spread; positivity
  refine ⟨∑ i, c i,sum_nonneg (fun i _ => pos i),fun n => ?_⟩
  by_cases z : n = 0
  · subst n
    simpa using earn_zero P y R 0 _ (states_pos ((0:ℝ) * ∑ i, rate (P i) (K i)))
  have hn : 1 ≤ n := by omega
  let L := fun i => repeatK (K i) n
  have hl : legal L := fun i => repeat_stoch _ _ (hk i)
  have w : ∑ i, rate (blocks P n i) (L i) = n * ∑ i, rate (P i) (K i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => repeat_rate (P i) (K i) n (hk i)
  let d : Allocation ι (states (n * ∑ i, rate (P i) (K i))) :=
    ⟨fun i => register (blocks P n i) (L i),fun _ => states_pos _,
      simultaneous_fit (blocks P n) L hl w.le⟩
  obtain ⟨m,rows,e⟩ := local_code (blocks P n) (observe n y) L hl
  have b : ∑ i, allowance (spread (blocks P n i) (L i)) ≤ (∑ i, c i)*√(n:ℝ) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    apply (min_le_left _ _).trans
    have a : spread (blocks P n i) (L i) = √(n:ℝ) * spread (P i) (K i) :=
      repeat_spread (P i) (K i) n (hk i)
    rw [a]
    unfold c
    linarith only [mul_le_mul_of_nonneg_left
      (one_le_sqrt.mpr (show (1:ℝ) ≤ n by exact_mod_cast hn)) log2_pos.le]
  refine ⟨d,m,?_,?_⟩
  · intro j x z eq
    apply rows
    funext u
    unfold L repeatK together
    exact prod_congr rfl fun k _ => congrFun (bl j _ _ (eq k)) (u k)
  unfold L at e
  rw [value_scale P y K hk n] at e
  exact (sub_le_sub_left b _).trans e

#print axioms hidden_point
end DelayedInformation.Blocks

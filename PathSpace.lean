import RealPlans

/-! A closed set of calendar paths. All coordinates after the terminal cut
are forced to zero by monotonicity. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

namespace Clock

abbrev Paths (ι : Type) := (ι → Point) × (ι → ℕ → ℝ)

variable {ι : Type} [Fintype ι] [LinearOrder ι] {T : ℕ} (τ : Clock ι T)
    (n : ι → ℕ) (H₀ : ι → ℝ) (A : ι → Set Point) (c h κ B : ℕ → ℝ)

def paths : Set (Paths ι) :=
  {z | (∀ i, z.1 i ∈ A i) ∧ (∀ t, t ≤ T → ∑ i, z.2 i t ≤ B t) ∧
    ∀ i, (∀ t, 0 ≤ z.2 i t) ∧
      (∀ t, t ≤ τ.a i → z.2 i t = 0) ∧ z.2 i T = 0 ∧
      z.2 i (τ.d i) = n i * (z.1 i).1 ∧
      (∀ t, τ.a i < t → t ≤ τ.d i →
        n i * (z.1 i).1 ≤ z.2 i t ∧ z.2 i t ≤ n i * H₀ i) ∧
      (∀ t, τ.d i < t → z.2 i t ≤ n i * ((z.1 i).1 - (z.1 i).2)) ∧
      (∀ t, τ.a i < t → t ≠ τ.d i → z.2 i (t+1) ≤ z.2 i t)}

theorem paths_closed (ca : ∀ i, IsCompact (A i)) : IsClosed (τ.paths n H₀ A B) := by
  simp only [paths,Set.setOf_and,Set.setOf_forall]
  apply IsClosed.inter
  · exact isClosed_iInter fun i => (ca i).isClosed.preimage
      (show Continuous (fun z : Paths ι => z.1 i) by fun_prop)
  repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro
  all_goals first | exact isClosed_le (by fun_prop) (by fun_prop) |
    exact isClosed_eq (by fun_prop) (by fun_prop)

theorem paths_compact (ca : ∀ i, IsCompact (A i)) (nb : ∀ t, 0 ≤ B t) :
    IsCompact (τ.paths n H₀ A B) := by
  have u : IsCompact (Set.univ.pi A) := isCompact_univ_pi ca
  have v : IsCompact (Set.univ.pi (fun _ : ι =>
      Set.univ.pi (fun t => Set.Icc (0:ℝ) (B t)))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine (u.prod v).of_isClosed_subset (τ.paths_closed n H₀ A B ca) ?_
  intro z hz
  refine ⟨fun i _ => hz.1 i,fun i _ t _ => ⟨(hz.2.2 i).1 t,?_⟩⟩
  by_cases e : t ≤ T
  · exact (single_le_sum (f := fun j => z.2 j t)
      (fun j _ => (hz.2.2 j).1 t) (mem_univ i)).trans (hz.2.1 t e)
  obtain ⟨_,_,end0,_,_,_,fall⟩ := hz.2.2 i
  have a := τ.dates i
  have d := τ.valid i
  have bound (j) (l : T ≤ j) : z.2 i j ≤ 0 := by
    induction j,l using Nat.le_induction with
    | base => exact end0.le
    | succ j b ih => exact (fall j (by omega) (by omega)).trans ih
  exact (bound t (by omega)).trans (nb _)

theorem paths_nonempty (za : ∀ i, (0,0) ∈ A i) (nn : ∀ i, 0 ≤ H₀ i) (nb : ∀ t, 0 ≤ B t) :
    (τ.paths n H₀ A B).Nonempty := by
  refine ⟨(fun _ => (0,0),fun _ _ => 0),za,?_,?_⟩
  · simpa using fun t (_ : t ≤ T) => nb t
  intro i
  simp [mul_nonneg (Nat.cast_nonneg (n i)) (nn i)]

#print axioms paths_compact
end Clock
end DelayedInformation.Blocks

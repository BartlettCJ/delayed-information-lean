import RowBlocks

/-! An exact product-cardinality budget. Each feasible width may be
any positive integer, independently of its being a power of two. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι Y : Type} [Fintype ι] [DecidableEq ι]
variable {X V T : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (V i)]
variable [∀ i, DecidableEq (V i)]
variable [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
variable (P : ∀ i, Source (X i))

theorem collect_H (m : ∀ i, X i → V i) :
    H (independent P) (collect m) = ∑ i, H (P i) (m i) := by
  let K : Family X V := fun i => code (m i)
  have e : together K = code (collect m) := by
    funext x u
    simp only [together, K, collect, code, Fintype.prod_boole, funext_iff]
  rw [← code_rate, ← e, rate_product P K (fun i => code_ok _)]
  exact sum_congr rfl fun i _ => code_rate (P i) (m i)

structure Allocation (ι : Type) [Fintype ι] (B : ℕ) where
  size : ι → ℕ
  pos : ∀ i, 0 < size i
  fits : ∏ i, size i ≤ B

variable {B : ℕ}

abbrev Msg (d : Allocation ι B) (i : ι) := Fin (d.size i)

instance (d : Allocation ι B) (i : ι) : Nonempty (Msg d i) := ⟨⟨0,d.pos i⟩⟩

def emptyAlloc (ι : Type) [Fintype ι] (hb : 1 ≤ B) : Allocation ι B where
  size := fun _ => 1
  pos := fun _ => Nat.one_pos
  fits := by simpa using hb

theorem capacity (d : Allocation ι B) (m : ∀ i, X i → Msg d i) :
    H (independent P) (collect m) ≤ log B := by
  apply (entropy_cap _ _).trans
  apply log_le_log (by positivity)
  simp only [Fintype.card_pi, Msg, Fintype.card_fin, Nat.cast_le]
  exact d.fits

variable (t : ∀ i, X i → T i)

def sumLoss (d : Allocation ι B) := ∑ i, loss (P i) (t i) (Msg d i)

def aggregate (B : ℕ) := sInf (Set.range (fun d : Allocation ι B => sumLoss P t d))

omit [DecidableEq ι] in
theorem aggregate_le (d : Allocation ι B) : aggregate P t B ≤ sumLoss P t d := by
  apply csInf_le _ (Set.mem_range_self d)
  refine ⟨0,?_⟩
  rintro _ ⟨d,rfl⟩
  exact sum_nonneg (fun _ _ => loss_nn _ _ _)

omit [DecidableEq ι] in
theorem le_aggregate (hb : 1 ≤ B) (r : ℝ)
    (le : ∀ d : Allocation ι B, r ≤ sumLoss P t d) : r ≤ aggregate P t B := by
  refine le_csInf ⟨_,emptyAlloc ι hb,rfl⟩ ?_
  rintro _ ⟨d,rfl⟩
  exact le d

theorem best_labels (d : Allocation ι B) :
    ∃ g : ∀ i, T i → Msg d i, sumLoss P t d =
      H (independent P) (collect t) -
      H (independent P) (collect (fun i => g i ∘ t i)) := by
  choose g hg using fun i => loss_attained (P i) (t i) (Msg d i)
  refine ⟨g,?_⟩
  rw [collect_H,collect_H,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => hg i)

variable [Fintype Y] [DecidableEq Y] (f : (∀ i, X i) → Y)
def gains (B : ℕ) : Set ℝ :=
  {r | ∃ (d : Allocation ι B) (m : ∀ i, X i → Msg d i),
    H (independent P) f - cond (independent P) f (collect m) = r}

def relevance (B : ℕ) := sSup (gains P f B)

theorem gains_ne (hb : 1 ≤ B) : (gains P f B).Nonempty :=
  ⟨_,emptyAlloc ι hb,fun _ _ => ⟨0,Nat.one_pos⟩,rfl⟩

theorem feasible_le (d : Allocation ι B) (m : ∀ i, X i → Msg d i) :
    H (independent P) f - cond (independent P) f (collect m) ≤ relevance P f B := by
  refine le_csSup (s := gains P f B) ?_ ⟨d,m,rfl⟩
  refine ⟨H (independent P) f,?_⟩
  rintro _ ⟨d,m,rfl⟩
  exact sub_le_self _ (cond_nn _ _ _)

omit [DecidableEq ι] in
theorem harmonic [Nonempty ι] (α : ι → ℝ) (hα : ∀ i, 0 < α i) (e : ι → ℝ) (r : ℝ)
    (bounds : ∀ i, α i * e i ≤ r) :
    (∑ i, (α i)⁻¹)⁻¹ * (∑ i, e i) ≤ r := by
  have hp : 0 < ∑ i, (α i)⁻¹ := sum_pos (fun i _ => inv_pos.mpr (hα i)) univ_nonempty
  rw [inv_mul_le_iff₀ hp, sum_mul]
  exact sum_le_sum fun i _ => (le_inv_mul_iff₀ (hα i)).mpr (bounds i)

end DelayedInformation.Blocks

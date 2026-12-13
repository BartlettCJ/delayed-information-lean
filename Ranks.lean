import Tilt

/-! Order the auxiliary letters by decreasing Q(u)/T(u). A fixed order
on letters resolves ties. Rank counts earlier letters and starts at zero. -/
noncomputable section
open Finset
namespace DelayedInformation.Clocks

variable {U : Type} [Fintype U]
def prior (s : U → ℝ) (v u : U) :=
  s u < s v ∨ (s u = s v ∧ Fintype.equivFin U v < Fintype.equivFin U u)

theorem tr {s : U → ℝ} {v u w : U} (a : prior s v u) (b : prior s u w) :
    prior s v w := by
  rcases a with a|⟨a,c⟩ <;> rcases b with b|⟨b,d⟩
  · exact Or.inl (b.trans a)
  · exact Or.inl (b.trans_lt a)
  · exact Or.inl (b.trans_eq a)
  · exact Or.inr ⟨b.trans a,c.trans d⟩

theorem strict (s : U → ℝ) (u : U) : ¬prior s u u := by simp [prior]

theorem total {s : U → ℝ} {v u : U} (h : u ≠ v) : prior s v u ∨ prior s u v := by
  rcases lt_trichotomy (s u) (s v) with a|a|a
  · exact Or.inl (Or.inl a)
  · rcases lt_or_gt_of_ne ((Fintype.equivFin U).injective.ne h) with c|c
    · exact Or.inr (Or.inr ⟨a.symm,c⟩)
    · exact Or.inl (Or.inr ⟨a,c⟩)
  · exact Or.inr (Or.inl a)

open scoped Classical
def prev (s : U → ℝ) (u : U) := univ.filter fun v => prior s v u

theorem earlier {s : U → ℝ} {v u : U} (h : prior s v u) : (prev s v).card < (prev s u).card := by
  apply card_lt_card
  constructor
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _,tr (mem_filter.mp hw).2 h⟩
  · intro e
    exact strict s v (mem_filter.mp (e (mem_filter.mpr ⟨mem_univ _,h⟩))).2

def place (s : U → ℝ) (u : U) : Fin (Fintype.card U) :=
  ⟨(prev s u).card,by
    rw [← card_univ]
    exact card_lt_card ⟨subset_univ _,fun h => strict s u (mem_filter.mp (h (mem_univ u))).2⟩⟩

theorem unique_place (s : U → ℝ) : Function.Injective (place s) := by
  intro u v h
  by_contra e
  have eq : (prev s u).card = (prev s v).card := congrArg Fin.val h
  exact (total (s:=s) e).elim (fun a => (earlier a).ne eq.symm) (fun a => (earlier a).ne eq)

theorem place_sum (s : U → ℝ) (u : U) :
    ((place s u).val:ℝ) = ∑ v, if prior s v u then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

#print axioms unique_place
end DelayedInformation.Clocks

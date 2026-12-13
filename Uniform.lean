import TerminalOpt

/-! Draw independent errors and uniform observations. Changing coordinates
by subtracting those errors gives the required independent uniform inputs. -/
noncomputable section
open Finset
namespace DelayedInformation.Blocks

variable {E : Type} [Fintype E] (P : Source E) (A : Type) [Fintype A] [Nonempty A]

def world : Source (E × A) where
  p w := P.p w.1 / Fintype.card A
  pos w := div_pos (P.pos _) (by positivity)
  total := by
    have h : (Fintype.card A:ℝ) ≠ 0 := by positivity
    simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ h,P.total]

def errors : Coordinate (world P A) P where
  read := Prod.fst
  put w v := (v,w.2)
  read_put _ _ := rfl
  average := by
    intro g
    simp only [Fintype.sum_prod_type,world]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [← sum_mul,← DelayedInformation.sum_div,P.total,mul_sum]
    apply sum_congr rfl
    intro e _
    ring

theorem uniform_translation [AddCommGroup A] (e : E → A) (g : E → A → ℝ) :
    (∑ w, (world P A).p w * g w.1 (w.2 - e w.1)) =
      ∑ u, ∑ x, P.p u / Fintype.card A * g u x := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  let b : A ≃ A := ⟨fun a => a-e u,fun x => x+e u,
    fun _ => sub_add_cancel _ _,fun _ => add_sub_cancel_right _ _⟩
  exact b.sum_comp (fun x => P.p u / Fintype.card A * g u x)

#print axioms uniform_translation
end DelayedInformation.Blocks

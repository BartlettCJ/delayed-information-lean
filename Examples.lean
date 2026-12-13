import Extremes

/-! Two fair bits. Check both a nonempty and a collapsed interval.
The logarithms and rates here are in nats. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Examples

def fair : Source Bool where
  p _ := 1/2
  pos _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

def inputs (_ : Bool) := fair
def parity (x : Bool → Bool) := xor (x false) (x true)

theorem flat_part (i a b : Bool) : part parity i a = part parity i b := by
  apply (part_iff parity i a b).mpr
  exact .rel _ _ ⟨fun _ => a,fun _ => b,rfl,rfl,by simp [parity]⟩

theorem separates (i : Bool) : Function.Injective (row parity i) := by
  intro a b he
  have h := (row_iff parity i a b).mp he (fun _ => false)
  cases i <;> simpa [parity,Function.update] using h

theorem part_zero (i : Bool) : H (inputs i) (part parity i) = 0 := by
  rw [show part parity i = fun _ => part parity i false from
    funext fun a => flat_part i a false, ← code_rate]
  exact congrArg Prod.fst (code_zero (inputs i) id (part parity i false))

theorem row_one (i : Bool) : H (inputs i) (row parity i) = log 2 := by
  have e := (coarsen (inputs i) id (row parity i) (fun _ _ h => separates i h)).2.mpr
    (fun _ _ h => congrArg _ h)
  rw [← e]
  have m (y : Bool) : mass (inputs i) id y = 1/2 := by
    have ecell : cell (id : Bool → Bool) y = {y} := by ext; simp
    simp only [mass, ecell, sum_singleton]
    rfl
  unfold H
  simp only [m,Fintype.sum_bool,negMulLog_def,one_div,log_inv]
  ring

/-- Conversion to bits is explicit, including the two equality endpoints. -/
theorem parity_interval (r : ℝ) (hr : 0 ≤ r) :
    G inputs parity (r * log 2) < F inputs parity (r * log 2) ↔ 0 < r ∧ r < 2 := by
  have h : 0 < log 2 := log_pos (by norm_num)
  rw [theorem9 inputs parity (mul_nonneg hr h.le)]
  simp only [Fintype.sum_bool, part_zero, row_one, zero_add]
  rw [← two_mul, mul_lt_mul_iff_of_pos_right h, mul_pos_iff_of_pos_right h]

/-- If the observation returns both inputs directly, equality holds at every rate. -/
theorem direct_equal (R : ℝ) (hr : 0 ≤ R) : G inputs id R = F inputs id R := by
  have c : localObservation (X := fun _ : Bool => Bool) id :=
    ⟨fun _ => id,fun _ _ => Iff.rfl⟩
  have eq := (collapse (independent inputs) id).mpr c
  rw [low, high, label_entropy, label_entropy] at eq
  rw [outside _ _ hr, eq]
  exact le_total _ _

#print axioms parity_interval
#print axioms direct_equal
end DelayedInformation.Examples

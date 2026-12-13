import Frontier

/-! Convert the tuple formulation to the sum of separate rates for independent inputs. -/
noncomputable section
open Finset Real
namespace DelayedInformation

variable {ι Y : Type} [Fintype ι] [DecidableEq ι]
variable {X V : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (V i)]

theorem average_coordinate (p : ∀ i, X i → ℝ) (norm : ∀ i, ∑ a, p i a = 1)
    (i : ι) (g : X i → ℝ) :
    (∑ x : ∀ j, X j, (∏ j, p j (x j)) * g (x i)) = ∑ a, p i a * g a := by
  let q := Function.update p i (fun a => p i a * g a)
  have one (x : ∀ j, X j) :
      (∏ j, p j (x j)) * g (x i) = ∏ j, q j (x j) := by
    rw [← mul_prod_erase _ (fun j => p j (x j)) (mem_univ i),
        ← mul_prod_erase _ (fun j => q j (x j)) (mem_univ i)]
    have e : (∏ j ∈ univ.erase i, q j (x j)) = ∏ j ∈ univ.erase i, p j (x j) :=
      prod_congr rfl fun j h => by simp [q, Function.update_of_ne (mem_erase.mp h).1]
    rw [e]
    simp only [q, Function.update_self]
    ring
  simp_rw [one]
  rw [← Fintype.prod_sum q, prod_eq_single i]
  · simp [q]
  · intro j _ h
    simpa [q,Function.update_of_ne h] using norm j
  · exact fun h => (h (mem_univ _)).elim

theorem entropy_product (p : ∀ i, X i → ℝ) (norm : ∀ i, ∑ a, p i a = 1) :
    (∑ x : ∀ j, X j, negMulLog (∏ j, p j (x j))) =
      ∑ j, ∑ a, negMulLog (p j a) := by
  have h (x : ∀ j, X j) :
      negMulLog (∏ j, p j (x j)) = ∑ i, (∏ j, p j (x j)) * (-log (p i (x i))) := by
    rw [← mul_sum]
    by_cases e : ∀ j ∈ univ, p j (x j) ≠ 0
    · simp only [negMulLog_def, Real.log_prod _ _ e, sum_neg_distrib]
      ring
    · push_neg at e
      obtain ⟨j,hj,hz⟩ := e
      rw [prod_eq_zero hj hz, negMulLog_zero, zero_mul]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [average_coordinate p norm i (fun a => -log (p i a))]
  simp [negMulLog_def]

variable (P : ∀ i, Source (X i))

def independent : Source (∀ i, X i) where
  p x := ∏ i, (P i).p (x i)
  pos x := prod_pos fun i _ => (P i).pos _
  total := by
    rw [← Fintype.prod_sum (fun i => (P i).p)]
    exact prod_eq_one fun i _ => (P i).total

omit [∀ i, Fintype (V i)] in
theorem output_product (K : Family X V) (u : ∀ i, V i) :
    out (independent P) (together K) u = ∏ i, out (P i) (K i) (u i) := by
  unfold out
  rw [Fintype.prod_sum (fun i a => (P i).p a * K i a (u i))]
  exact sum_congr rfl fun x _ => (prod_mul_distrib).symm

theorem rate_product (K : Family X V) (hk : legal K) :
    rate (independent P) (together K) = ∑ i, rate (P i) (K i) := by
  have norm (i : ι) : ∑ v, out (P i) (K i) v = 1 := by
    unfold out
    rw [sum_comm]
    simp_rw [← mul_sum, fun a => (hk i a).2, mul_one]
    exact (P i).total
  have rowH (x : ∀ i, X i) : (∑ u, negMulLog (together K x u)) =
      ∑ i, ∑ v, negMulLog (K i (x i) v) :=
    entropy_product (fun i => K i (x i)) (fun i => (hk i (x i)).2)
  unfold rate
  simp_rw [output_product, rowH]
  rw [entropy_product (fun i => out (P i) (K i)) norm, sum_sub_distrib]
  congr 1
  simp only [mul_sum (s := univ (α := ι))]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => average_coordinate (fun j => (P j).p)
    (fun j => (P j).total) i (fun a => ∑ v, negMulLog (K i a v))

variable [∀ i, DecidableEq (X i)]
theorem label_entropy (g : ∀ i, X i → X i) :
    H (independent P) (labels g) = ∑ i, H (P i) (g i) := by
  let K : Family X X := fun i => code (g i)
  have e : together K = code (labels g) := by
    funext x u
    simp only [together, K, labels, code, Fintype.prod_boole, funext_iff]
  rw [← code_rate, ← e, rate_product P K (fun i => code_ok _)]
  exact sum_congr rfl fun i _ => code_rate (P i) (g i)

variable [Fintype Y] [DecidableEq Y] (f : (∀ i, X i) → Y)
def separate (V : ι → Type) [∀ i, Fintype (V i)] : Set Point :=
  (fun K : Family X V => (∑ i, rate (P i) (K i), value (independent P) f (together K))) ''
    {K | legal K}

omit [∀ i, DecidableEq (X i)] in
theorem sep_eq : separate P f V = sepSet (independent P) f V := by
  apply Set.image_congr
  intro K hK
  simp only [pt, rate_product P K hK]

/-- The single-letter interval of Theorem 9. Arbitrary finite
auxiliary alphabets containing the input alphabets, with all stochastic
encoders and arbitrary finite time sharing. The joint side has no cap. -/
theorem interval [∀ i, Nonempty (X i)] [∀ i, DecidableEq (V i)]
    (emb : ∀ i, X i ↪ V i) {R : ℝ} (hr : 0 ≤ R) :
    best (separate P f V) R < best (jointSet (independent P) f) R ↔
      (∑ i, H (P i) (part f i)) < R ∧ R < (∑ i, H (P i) (row f i)) := by
  rw [sep_eq, frontier _ _ emb hr, low, high, label_entropy, label_entropy]

#print axioms interval
end DelayedInformation

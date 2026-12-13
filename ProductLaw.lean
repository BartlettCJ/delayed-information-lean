import CriticalSingle

noncomputable section
open Real Finset
namespace DelayedInformation.Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable (P : ∀ i, Source (X i))

def jobEntropy := ∑ i, H (P i) id
def totalVar := ∑ i, variance (P i) id
def totalSd := ∑ i, √(variance (P i) id)

theorem product_h : H (independent P) id = jobEntropy P :=
  collect_H P (V:=X) (fun _ => id)

theorem product_variance : variance (independent P) id = totalVar P := by
  let f := fun i => noise (P i) id
  have eq (x : ∀ i, X i) : noise (independent P) id x = ∑ i, f i (x i) := by
    simp only [noise,surprise,id_eq,atom_mass,product_h,jobEntropy,f]
    simp only [independent,log_prod
      (univ : Finset ι) (fun i => (P i).p (x i)) (fun i _ => ((P i).pos _).ne'),
      sum_sub_distrib,sum_neg_distrib]
  have diag (i : ι) : ∑ x, (independent P).p x * (f i (x i) * f i (x i)) = variance (P i) id := by
    simp only [← sq]
    exact average_coordinate (fun j => (P j).p) (fun j => (P j).total) i (fun x => f i x ^ 2)
  have off (i j : ι) (ne : j ≠ i) :
      ∑ x, (independent P).p x * (f i (x i) * f j (x j)) = 0 := by
    have u := fresh P i (fun x => f i (x i) * f j (x j))
    have z : ∑ a, (P i).p a * f i a = 0 := noise_zero _ _
    simp only [Function.update_self,Function.update_of_ne ne,← mul_assoc,← sum_mul,z,zero_mul,
      mul_zero,sum_const_zero] at u
    simpa only [mul_assoc] using u.symm
  unfold variance second avg
  simp_rw [eq,sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,sum_eq_single i]
  · exact diag i
  · exact fun j _ ne => off i j ne
  · simp

theorem array_h (n : ℕ) : H (independent (blocks P n)) id = n*jobEntropy P := by
  rw [product_h,jobEntropy,jobEntropy,mul_sum]
  exact sum_congr rfl fun i _ => repeat_entropy (P i) id n

theorem array_loss (n m : ℕ) :
    loss (independent (blocks P n)) id (Fin m) = loss (iid (independent P) n) id (Fin m) := by
  let e := transposeX n X
  have eq (g : Block n (∀ i, X i) → Fin m) :
      H (independent (blocks P n)) (g ∘ e) = H (iid (independent P) n) g :=
    same_output P id n g
  have h : H (iid (independent P) n) id = n*jobEntropy P := by
    rw [← product_h]
    exact repeat_entropy _ id _
  unfold loss
  rw [array_h,h]
  congr 2
  ext u
  simp only [Set.mem_range,Function.comp_id]
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨g ∘ e.symm,?_⟩
    rw [← eq,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
  · rintro ⟨g,rfl⟩
    exact ⟨_,eq g⟩

#print axioms product_variance
#print axioms array_loss
end DelayedInformation.Blocks

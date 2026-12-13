import CriticalBins
import Splitting
import TerminalOpt

/-! A uniform expansion with one lower estimate covering arbitrarily
unbalanced widths. All offsets and constants here are in nats. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

def gaussianTerm (s : ℝ) (n : ℕ) := s * √((n:ℝ)/(2*π))

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (P : Source Ω)
def mainTerm (n m : ℕ) :=
  centralTerm (n * H P id) (gaussianTerm (√(variance P id)) n) m

theorem one_law (s : 0 < variance P id) (A : ℝ) (ha : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → K ≤ √(n:ℝ) → ∀ m : ℕ, 0 < m →
      mainTerm P n m - K/√(n:ℝ) ≤ loss (iid P n) id (Fin m) ∧
      (|n*H P id - log m| ≤ A →
        loss (iid P n) id (Fin m) ≤ mainTerm P n m + K/√(n:ℝ)) := by
  obtain ⟨C,hc,h⟩ := central_iid P s
  let K := (4+A+6*exp A)*C
  have le : C ≤ K := by unfold K; nlinarith [mul_pos (exp_pos A) hc]
  refine ⟨K,hc.trans_le le,fun n hn hk m hm => ?_⟩
  have p : 0 < √(n:ℝ) := by positivity
  have a := h n hn ((div_le_one p).mpr (le.trans hk))
  refine ⟨(sub_le_sub_left (div_le_div_of_nonneg_right le p.le) _).trans (a.lower hm),fun off => ?_⟩
  have e : exp A * (C/√(n:ℝ)) ≤ 1/4 := by
    rw [← mul_div_assoc,div_le_iff₀ p]
    unfold K at hk
    nlinarith [mul_pos (exp_pos A) hc]
  unfold K mainTerm gaussianTerm
  rw [mul_div_assoc]
  exact a.upper hm off e

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def radius (ι : Type) [Fintype ι] := (Fintype.card ι + 2:ℝ)*log 2

theorem even_bits (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (n : ℕ) :
    ∃ d : Allocation ι (states (n * ∑ i, v i)),
      (∀ i, ∃ k : ℕ, d.size i = 2^k) ∧
      (∑ i, log (d.size i)) = log (states (n * ∑ i, v i)) ∧
      ∀ i, |n*v i - log (d.size i)| ≤ radius ι := by
  let cap := fun i => ⌈(n:ℝ) * v i / log 2⌉₊
  let r := (n:ℝ) * ∑ i, v i
  have hr : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun i _ => hv i))
  have h : bits r ≤ ∑ i, cap i := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply (Nat.floor_le (div_nonneg hr log2_pos.le)).trans
    unfold r
    rw [mul_sum,DelayedInformation.sum_div,Nat.cast_sum]
    exact sum_le_sum fun _ _ => Nat.le_ceil _
  obtain ⟨w,hw,e⟩ := fill cap _ h
  let d := widths w e.le
  have total : ∑ i, log (d.size i) = log (states r) := by
    simp only [d,width_eq,← sum_mul,← Nat.cast_sum,e,states,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have a (i) : log (d.size i) ≤ n*v i + log 2 := by
    rw [width_eq]
    have le : (w i:ℝ) ≤ ↑(cap i) := by exact_mod_cast hw i
    have u := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg n) (hv i)) log2_pos.le)
    apply (mul_le_mul_of_nonneg_right (le.trans u.le) log2_pos.le).trans
    rw [add_mul,div_mul_cancel₀ _ log2_pos.ne',one_mul]
  refine ⟨d,fun i => ⟨w i,rfl⟩,total,fun i => abs_le.mpr ⟨?_,?_⟩⟩
  · unfold radius
    linarith only [a i,log2_pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)) log2_pos.le]
  have u := single_le_sum (f:=fun j => n*v j + log 2 - log (d.size j))
    (fun j _ => sub_nonneg.mpr (a j)) (mem_univ i)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,total] at u
  unfold radius
  have y := (rounding hr).1
  unfold r at y u
  dsimp only at u
  linarith only [u,y,log2_pos]

#print axioms one_law
#print axioms even_bits
end DelayedInformation.Blocks

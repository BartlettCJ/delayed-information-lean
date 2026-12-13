import ProductLoss

/-! Calendar cost on the reachable support, for arbitrary joint state maps. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

section
variable {W A D : Type} [Fintype W] [Fintype A] [DecidableEq A]
    [Fintype D] [DecidableEq D] {Z : ℕ → Type} [∀ t, Fintype (Z t)]
    [∀ t, DecidableEq (Z t)]
variable (P : Source W) (a : ℕ → W → A) (d : ℕ → W → D)
    (S : ∀ t, W → Z t) (T : ℕ)

def legalBank (B : ℕ → ℝ) :=
  (∀ u v, S 0 u = S 0 v) ∧ (∀ u v, S T u = S T v) ∧
  (∀ t, t < T → updates (S t) (S (t+1)) (a t) (d t)) ∧
  ∀ t, t ≤ T → reach (S t) ≤ states (B t)

def machineCost (c h κ : ℕ → ℝ) (ceil : Bool) :=
  ∑ t ∈ range T, (c t * eventLoss P (S t) (S (t+1)) (a t) (d t) +
    h t * H P (S (t+1)) + κ t * rent ceil (S (t+1)))

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω X Y : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
variable (P : ∀ i, Source (Ω i)) (x : ∀ i, Ω i → X i) (y : ∀ i, Ω i → Y i)
variable {r s k : ι → ℝ} (w : ∀ i, Window (r i) (s i) (k i))
    (c h κ : ℕ → ℝ) (T : ℕ) (B : ℕ → ℝ)

def arrivals (t : ℕ) := collect fun i => mask (w i).a t (x i)
def ports (t : ℕ) := collect fun i => mask (w i).d t (y i)

variable (f : ∀ i, Nested (x i) (r i) (s i) (k i))
def bank (t : ℕ) := collect fun i => jobState (w i) (f i) t

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] in
theorem bank_legal (sync : ∀ i, (w i).T = T)
    (fit : ∀ t, t ≤ T → ∑ i, (w i).V t ≤ B t) :
    legalBank (arrivals x w) (ports y w) (bank x w f) T B := by
  have e (t : ℕ) (h : ∀ i, (w i).V t = 0) (u v) : bank x w f t u = bank x w f t v := by
    funext i
    have one : states ((w i).V t) = 1 := by simp [h,states,bits]
    apply Fin.ext
    have a := (bank x w f t u i).isLt
    have b := (bank x w f t v i).isLt
    omega
  refine ⟨e _ (fun i => (w i).idle _ (Nat.zero_le _)),
    e _ (fun i => by rw [← sync i]; exact (w i).finish),?_,?_⟩
  · intro t _ u v s a d
    funext i
    exact path_causal (w i) (f i) (y i) t (u i) (v i)
      (congrFun s i) (congrFun a i) (congrFun d i)
  intro t ht
  exact card_le_univ _ |>.trans (alphabet _ (fun i => (w i).nn t) (fit t ht))

theorem bank_cost (sync : ∀ i, (w i).T = T) (hk : ∀ t, 0 ≤ κ t) (ceil : Bool) :
    machineCost (independent P) (arrivals x w) (ports y w) (bank x w f) T c h κ ceil ≤
    ∑ i, chargedCost (w i) c h κ (P i) (y i) (f i) := by
  haveI : Nonempty (∀ i, Ω i) := by
    by_contra e
    haveI := not_nonempty_iff.mp e
    have b := (independent P).total
    simp at b
  simp only [chargedCost,sync,machineCost]
  rw [sum_comm (s := univ)]
  apply sum_le_sum
  intro t _
  have a : rent ceil (bank x w f (t+1)) ≤ ∑ i, log (states ((w i).V (t+1))) := by
    let v := fun i => (w i).V (t+1)
    rw [← log_alphabet v]
    have b : reach (bank x w f (t+1)) ≤ Fintype.card (∀ i, Reg (v i)) := card_le_univ _
    have e : Fintype.card (∀ i, Reg (v i)) = 2^(∑ i, bits (v i)) := by
      simp only [Fintype.card_pi,Reg,Fintype.card_fin,states,prod_pow_eq_pow_sum]
    rw [e] at b ⊢
    exact rent_bound _ b _
  simp only [bank,arrivals,ports,product_loss,collect_H,resetAt,sum_add_distrib,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left a (hk t))

variable {D L Q : ι → ℝ}

theorem calendar_realise (sync : ∀ i, (w i).T = T)
    (fit : ∀ t, t ≤ T → ∑ i, (w i).V t ≤ B t)
    (hs : ∀ i, s i = H (P i) (x i)) (hc : ∀ t, 0 ≤ c t)
    (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t)
    (codes : ∀ i, Codes (P i) (x i) (y i) (r i) (s i) (k i) (D i) (L i) (Q i)) :
    ∃ g : ∀ i, Nested (x i) (r i) (s i) (k i),
      legalBank (arrivals x w) (ports y w) (bank x w g) T B ∧
      ∀ ceil, machineCost (independent P) (arrivals x w) (ports y w) (bank x w g)
        T c h κ ceil ≤ (∑ i, scheduleCost (w i) c h κ) +
          ∑ i, errorBill (w i) c h (D i) (L i) (Q i) := by
  choose g _ u using fun i => Codes.realise (P i) (y i) (w i) c h κ (hs i) hc hh hk (codes i)
  refine ⟨g,bank_legal x y w T B g sync fit, fun ceil => ?_⟩
  rw [← sum_add_distrib]
  exact (bank_cost P x y w c h κ T g sync hk ceil).trans (sum_le_sum fun i _ => u i)

#print axioms calendar_realise
end DelayedInformation.Blocks

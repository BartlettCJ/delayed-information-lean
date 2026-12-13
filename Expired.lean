import Live

/-! Information left by expired observations. The state may include
copies of earlier ports. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ω X Y : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
variable (P : ∀ i, Source (Ω i)) (x : ∀ i, Ω i → X i) (y : ∀ i, Ω i → Y i)
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
variable (g : (∀ i, Ω i) → A) (f : (∀ i, Ω i) → D)
variable {T : ℕ} (τ : Clock ι T)
namespace Clock

variable {Z : ℕ → Type} [∀ t, Fintype (Z t)] [∀ t, DecidableEq (Z t)]
  (S : ∀ t, (∀ i, Ω i) → Z t) {B : ℕ → ℝ}

variable (run : legalBank (τ.input x) (τ.output y) S T B)

def conditioned (t u : ℕ) := cond (independent P) (S t) (panel y (τ.past u))
def stock (t : ℕ) := τ.conditioned P y S t t - τ.conditioned P (complete Ω) S t t
def incoming (t : ℕ) := ∑ i, if t = τ.d i then delta P y (S t) i else 0

omit [∀ i, DecidableEq (Ω i)] in
theorem incoming_eq (t : ℕ) : τ.incoming P y S t =
    τ.conditioned P y S t t - τ.conditioned P y S t (t+1) := by
  have a := panel_chain P y (S t) _ (τ.initial t)
  have b := panel_chain P y (S t) _ (τ.initial (t+1))
  rw [past,sum_filter] at a b
  rw [show τ.conditioned P y S t t - τ.conditioned P y S t (t+1) =
      (H (independent P) (S t) - τ.conditioned P y S t (t+1)) -
      (H (independent P) (S t) - τ.conditioned P y S t t) by ring,
    conditioned,conditioned,past,past,← b,← a,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | omega | ring


theorem stock_nonneg (t : ℕ) : 0 ≤ τ.stock P y S t := by
  apply sub_nonneg.mpr
  apply cond_refine
  simp only [panel_eq,complete,id_eq]
  exact fun _ _ e i h => congrArg (y i) (e i h)

theorem occupancy (t : ℕ) : (∑ i, τ.live P S i t) + τ.stock P y S t =
    τ.conditioned P y S t t := by
  rw [stock,live_sum,conditioned,conditioned]
  ring

theorem empty_stock (t : ℕ) (e : ∀ u v, S t u = S t v) : τ.stock P y S t = 0 := by
  have z {D : Type} [Fintype D] [DecidableEq D] (f : (∀ i, Ω i) → D) :
      cond (independent P) (S t) f = 0 := cond_of_function _ _ _ (fun u v _ => e u v)
  simp only [stock,conditioned,z,sub_self]

variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (z : ∀ i, Ω i → V i)

def discarded (t : ℕ) :=
  τ.conditioned P z S t (t+1) + H (independent P) (τ.input x t) -
    τ.conditioned P z S (t+1) (t+1)

omit [∀ i, DecidableEq (Ω i)] in
include run in
theorem discarded_eq (t : ℕ) (ht : t < T)
    (read : ∀ i u v, z i u = z i v → y i u = y i v) :
    τ.discarded P x S z t =
      eventLoss (independent P) (S t) (S (t+1)) (τ.input x t) (panel z (τ.past (t+1))) := by
  have port (u v) (e : panel z (τ.past (t+1)) u = panel z (τ.past (t+1)) v) :
      τ.output y t u = τ.output y t v := by
    funext i
    simp only [output,collect,mask]
    split
    · exact congrArg some (read i _ _ ((panel_eq _ _ _ _).mp e i (by rw [past_iff]; omega)))
    rfl
  rw [loss_identity _ _ _ _ _ (fun u v a b e => run.2.2.1 t ht u v a b (port u v e))]
  unfold discarded conditioned panel input
  rw [fresh_chain P _ _ _ (τ.history x y t) (τ.reads x y S run _ ht.le) (τ.free x y t),
    disjoint_input]
  intro i
  by_cases e : t = τ.a i
  · have h : i ∉ τ.past (t+1) := by
      rw [past_iff]
      have a := τ.dates i
      omega
    right; simp [panelAt,h]
  left; simp [mask,e]

end Clock
end DelayedInformation.Blocks

import CutExcess
import HashPrefix
import FixedSeeds

/-! A live state holds a retained index and a shrinking prefix. A
residual state holds a shrinking prefix of a table on the index. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω X M J U Y D : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
    [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]
    [Fintype Y] [DecidableEq Y] [DecidableEq U] [Fintype D] [DecidableEq D]
variable (P : Source Ω) (x : Ω → X) (d : Ω → D) (m : Ω → M)
    (j : Ω → J) (y : Ω → Y) (u : Ω → U) {l w : ℕ} (h : w ≤ l)

def liveState (g : Table X l) := ((readTable h g ∘ x) &ₘ m)
def afterState (g : Table M l) := readTable h g ∘ m

theorem live_prefix [Nonempty M] (hm : ∀ a b, x a = x b → d a = d b → m a = m b)
    {r v D₀ : ℝ} (fits : w*log 2 + log (Fintype.card M) ≤ cond P x d)
    (width : v - log 2 ≤ w*log 2 + r) (base : r-D₀ ≤ cond P m d) :
    v - (D₀ + 2*log 2 + 1 + deviation P (ci P x d) (cond P x d)/2) ≤
      avg (randomTable X l) (fun g => cond P (liveState x m h g) d) := by
  have a := (hash_prefix P x (m &ₘ d) h).trans
    (add_le_add le_rfl (live_excess P x d m hm fits))
  simp only [liveState,chain,avg_add,avg_const]
  linarith only [a,width,base]

theorem after_prefix (hm : ∀ a b, x a = x b → d a = d b → m a = m b)
    (hj : ∀ a b, x a = x b → d a = d b → j a = j b)
    (hu : ∀ a b, m a = m b → j a = j b → d a = d b → u a = u b)
    {k v D₀ : ℝ} (budget : w*log 2 ≤ k) (width : v-log 2 ≤ w*log 2) (hj' : H P j ≤ D₀) :
    let r := residualInfo P x d y u
    v - (|k-avg P r| + D₀ + 2*log 2 + 1 + deviation P r (avg P r)/2) ≤
      avg (randomTable M l) (fun g => cond P (afterState m h g) (y &ₘ d)) := by
  have a := (hash_prefix P m (y &ₘ d) h).trans
    (add_le_add le_rfl (residual_excess P x d m j y u hm hj hu budget))
  dsimp only [afterState]
  linarith only [a,width,hj']

theorem word_width {b : ℕ} : log (Fintype.card (Word b)) = b*log 2 := by
  simp [Word,Fintype.card_fun,log_pow]

theorem bits_mono {a b : ℝ} (h : a ≤ b) : bits a ≤ bits b :=
  Nat.floor_mono (div_le_div_of_nonneg_right h log2_pos.le)

theorem bit_width {v : ℝ} (hv : 0 ≤ v) :
    v-log 2 ≤ (bits v:ℝ)*log 2 ∧ (bits v:ℝ)*log 2 ≤ v := by
  simpa only [states,Nat.cast_pow,Nat.cast_ofNat,log_pow] using rounding hv

theorem extra_bits {r v : ℝ} (p : 0 ≤ r) (e : r ≤ v) :
    v-log 2 ≤ ((bits v - bits r:ℕ):ℝ)*log 2 + r ∧
    ((bits v - bits r:ℕ):ℝ)*log 2 + log (states r) ≤ v := by
  rw [Nat.cast_sub (bits_mono e),states,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  constructor <;> linarith only [(bit_width p).2,(bit_width (p.trans e)).1,(bit_width (p.trans e)).2]

#print axioms live_prefix
#print axioms after_prefix
end DelayedInformation.Blocks

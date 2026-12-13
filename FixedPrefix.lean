import GatePost

/-! Hash prefixes above an arbitrary fixed index. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {W E : Type} [Fintype W] [Fintype E] [DecidableEq E]
  (P : Source W) (x : W → E) {r s : ℝ} (idx : W → Reg r)

def overhead (σ : ℝ) := 2*log 2 + 1 + σ/2

theorem fixed_prefix (nn : 0 ≤ r) (hs : s = H P x)
    (read : ∀ u v, x u = x v → idx u = idx v) {v : ℝ} (lo : r ≤ v) (hi : v ≤ s) :
    v - (r-H P idx + overhead √(variance P x)) ≤
      avg (randomTable E (bits s)) (fun g => H P (before x idx g v)) := by
  letI : Nonempty (Reg r) := ⟨⟨0,states_pos _⟩⟩
  let d := fun _ : W => ()
  have e (u) : ci P x d u = surprise P x u := by
    rw [ci_eq,surprise_same _ _ x (by simp [pair,d]),sub_eq_self]
    simp [surprise,mass,cell,d,P.total]
  have de : deviation P (ci P x d) (cond P x d) = √(variance P x) := by
    rw [funext e,cond_const]
    unfold deviation variance second noise
    apply congrArg Real.sqrt
    apply congrArg (avg P)
    funext u
    ring
  have b := extra_bits nn lo
  have cap : ((bits v - bits r : ℕ):ℝ)*log 2 + log (Fintype.card (Reg r)) ≤ cond P x d := by
    rw [cond_const,Fintype.card_fin]
    exact b.2.trans (hi.trans_eq hs)
  have l := live_prefix P x d idx ((Nat.sub_le (bits v) (bits r)).trans (bits_mono hi))
    (fun a b e _ => read a b e) cap b.1 (D₀ := r-H P idx) (by rw [cond_const]; linarith)
  rw [de] at l
  have a : v - (r-H P idx + overhead √(variance P x)) =
      v - (r-H P idx + 2*log 2 + 1 + √(variance P x)/2) := by unfold overhead; ring
  rw [a]
  apply l.trans_eq
  apply congrArg (avg _)
  funext g
  rw [cond_const]
  symm
  exact sameH P _ _ fun u z => by
    rw [before_eq x idx g lo hi]
    simp [liveState,pair]

#print axioms fixed_prefix
end DelayedInformation.Blocks

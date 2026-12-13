import PoolJoin

/-! Allocate the common account back to the individual windows. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

namespace Clock
variable {ι : Type} [Fintype ι] [LinearOrder ι] {T : ℕ} (τ : Clock ι T)
    (n : ι → ℕ) (H₀ : ι → ℝ) (A : ι → Set Point) (c h κ B : ℕ → ℝ)
variable (hc : ∀ t, 0 ≤ c t) (hh : ∀ t, 0 ≤ h t) (hk : ∀ t, 0 ≤ κ t)

variable (z : Front n H₀) (k : ι → ℝ) (q : ℕ → ℝ)
variable (sz : ∀ i, (z.2 i).T = T ∧ (z.2 i).a = τ.a i ∧ (z.2 i).d = τ.d i)
    (nn : ∀ i, 0 ≤ k i) {room : ℕ → ℝ} (v : Ledger.Valid T room (τ.deposits k) q)

def restore (sz : ∀ i, (z.2 i).T = T ∧ (z.2 i).a = τ.a i ∧ (z.2 i).d = τ.d i)
    (nn : ∀ i, 0 ≤ k i) (v : Ledger.Valid T room (τ.deposits k) q)
    (i : ι) : Window (n i * z.1 i) (n i * H₀ i) (k i) where
  T := T
  a := τ.a i
  d := τ.d i
  V t := (z.2 i).V t + τ.portion k q i t
  dates := τ.dates i
  valid := τ.valid i
  nn t := add_nonneg ((z.2 i).nn t) (τ.portion_step k q nn v i t).1
  idle t a := by
    rw [τ.portion_early k q i t (a.trans (τ.dates i).le),add_zero]
    exact (z.2 i).idle t (by rwa [(sz i).2.1])
  finish := by rw [τ.portion_end k q nn v i,add_zero,← (sz i).1,(z.2 i).finish]
  last := by rw [τ.portion_early k q i _ le_rfl,add_zero,← (sz i).2.2,(z.2 i).last]
  live t a d := by
    rw [τ.portion_early k q i t d,add_zero]
    exact (z.2 i).live t (by rwa [(sz i).2.1]) (by rwa [(sz i).2.2])
  after t d := by
    have l := (z.2 i).after t (by rwa [(sz i).2.2])
    rw [le_antisymm l ((z.2 i).nn t),zero_add]
    exact τ.portion_max k q nn v i t
  falling t a ne := by
    apply add_le_add
    · exact (z.2 i).falling t (by rwa [(sz i).2.1]) (by rwa [(sz i).2.2])
    simpa [ne] using (τ.portion_step k q nn v i t).2

theorem split_pool (nb : ∀ t, 0 ≤ B t) (f : ι → ℝ → ℝ)
    (hp : ∀ i, (z.1 i,f i (z.1 i)) ∈ A i) (nn : ∀ i, f i (z.1 i) ≤ z.1 i)
    (u : Ledger.feasible (τ.pool n H₀ c h κ B hc hh hk) (fun x i => n i * (x.1 i - f i (x.1 i))) z q) :
    Ledger.total (τ.pool n H₀ c h κ B hc hh hk) (fun x i => n i * (x.1 i - f i (x.1 i))) z q ∈
      τ.plans n H₀ A c h κ B := by
  let k := fun i => (n i:ℝ) * (z.1 i - f i (z.1 i))
  have kn (i) : 0 ≤ k i := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (nn i))
  have v : Ledger.Valid T ((τ.pool n H₀ c h κ B hc hh hk).room z) (τ.deposits k) q := by
    rw [τ.deposit_eq]
    exact u.2
  let w := τ.restore n H₀ z k q u.1 kn v
  have sw (i) : (w i).T = T ∧ (w i).a = τ.a i ∧ (w i).d = τ.d i := ⟨rfl,rfl,rfl⟩
  have eq (t : ℕ) (ht : t ≤ T) : ∑ i, (w i).V t = (∑ i, (z.2 i).V t) + q t := by
    change (∑ i, ((z.2 i).V t + τ.portion k q i t)) = _
    rw [sum_add_distrib,τ.portion_sum k q v t ht]
  refine ⟨fun i => (z.1 i, f i (z.1 i)),hp,w,sw,?_,τ.cost_split n H₀ c h κ z k q w sw u.1 eq⟩
  intro t ht
  rw [eq t ht]
  cases t with
  | zero =>
    have l (i) := (z.2 i).idle 0 (Nat.zero_le _)
    simpa [l,v.start] using nb 0
  | succ t => exact le_sub_iff_add_le'.mp (v.fits t ht)

end Clock
end DelayedInformation.Blocks

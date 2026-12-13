import ResidualIID

/-! Causal registers for one job. Real targets are in nats. Each
surviving state lies in the exact integer bit alphabet for its cut. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω X Y D : Type} [Fintype Ω] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype D] [DecidableEq D]

abbrev Reg (v : ℝ) := Fin (states v)

def nameReg (v : ℝ) (A : Type) [Fintype A] (e : Fintype.card A = states v) :=
  Fintype.equivFinOfCardEq e

def liveName {r v : ℝ} (h : r ≤ v) :=
  nameReg v (Word (bits v - bits r) × Reg r) (by
    simp only [Word,Reg,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin,states,← pow_add,Nat.sub_add_cancel (bits_mono h)])

def residualName (v : ℝ) := nameReg v (Word (bits v)) (by
  simp [Word,states,Fintype.card_fun])

structure Nested (x : Ω → X) (r s k : ℝ) where
  live : ∀ v, Ω → Reg v
  after : ∀ v, Ω → Reg v
  read : ∀ v, r ≤ v → v ≤ s → ∀ a b, x a = x b → live v a = live v b
  trim : ∀ v w, r ≤ w → w ≤ v → v ≤ s → ∀ a b, live v a = live v b → live w a = live w b
  atPort : ∀ v, v ≤ k → ∀ a b, live r a = live r b → after v a = after v b
  later : ∀ v w, w ≤ v → v ≤ k → ∀ a b, after v a = after v b → after w a = after w b

variable (x : Ω → X) {r s k : ℝ}
  (m : Ω → Reg r)
  (g : Table X (bits s)) (j : Table (Reg r) (bits s))

def before (v : ℝ) (a : Ω) : Reg v :=
  if h : r ≤ v ∧ v ≤ s then liveName h.1
    (readTable ((Nat.sub_le _ _).trans (bits_mono h.2)) g (x a),m a)
  else ⟨0,states_pos _⟩

def afterPort (v : ℝ) (a : Ω) : Reg v :=
  if h : v ≤ s then residualName v (readTable (bits_mono h) j (m a))
  else ⟨0,states_pos _⟩

omit [Fintype Ω] [Fintype X] [DecidableEq X] in
theorem before_eq {v : ℝ} (e : r ≤ v) (u : v ≤ s) (a b : Ω) :
    before x m g v a = before x m g v b ↔
      readTable ((Nat.sub_le (bits v) (bits r)).trans (bits_mono u)) g (x a) =
        readTable ((Nat.sub_le (bits v) (bits r)).trans (bits_mono u)) g (x b) ∧ m a = m b := by
  simp [before,e,u,liveName]

omit [Fintype Ω] [Fintype X] [DecidableEq X] in
theorem endpoint_eq (u : r ≤ s) (a b : Ω) : before x m g r a = before x m g r b ↔ m a = m b := by
  rw [before_eq x m g le_rfl u]
  letI z : IsEmpty (Fin (bits r - bits r)) := by rw [Nat.sub_self]; infer_instance
  exact and_iff_right (funext fun i => isEmptyElim i)

omit [Fintype Ω] in
theorem after_eq {v : ℝ} (e : v ≤ s) (a b : Ω) :
    afterPort m j v a = afterPort m j v b ↔
      readTable (bits_mono e) j (m a) = readTable (bits_mono e) j (m b) := by
  simp [afterPort,e,residualName]

def nest (rs : r ≤ s) (ks : k ≤ s) (hm : ∀ a b, x a = x b → m a = m b) : Nested x r s k where
  live := before x m g
  after := afterPort m j
  read v e u a b h := (before_eq x m g e u a b).mpr ⟨by rw [h],hm a b h⟩
  trim v w lo h hi a b e := by
    obtain ⟨p,q⟩ := (before_eq x m g (lo.trans h) hi a b).mp e
    exact (before_eq x m g lo (h.trans hi) a b).mpr
      ⟨shorten _ _ (Nat.sub_le_sub_right (bits_mono h) _) p,q⟩
  atPort v e a b h := by
    apply (after_eq m j (e.trans ks) a b).mpr
    rw [(endpoint_eq x m g rs a b).mp h]
  later v w h hi a b e := by
    apply (after_eq m j (h.trans (hi.trans ks)) a b).mpr
    exact shorten _ _ (bits_mono h) ((after_eq m j (hi.trans ks) a b).mp e)

structure DesignBounds (P : Source Ω) (x : Ω → X) (y : Ω → Y)
    (r s k D₀ L Q : ℝ) (R : Source D) (f : D → Nested x r s k) : Prop where
  live : ∀ v, r ≤ v → v ≤ s → v - L ≤ avg R (fun d => H P ((f d).live v))
  gain : r-k-D₀ ≤ avg R (fun d => H P ((f d).live r) - cond P ((f d).live r) y)
  post : ∀ v, 0 ≤ v → v ≤ k → v - Q ≤ avg R (fun d => cond P ((f d).after v) y)

#print axioms nest
end DelayedInformation.Blocks

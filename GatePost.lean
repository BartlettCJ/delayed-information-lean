import LocalRealise

/-! All post-observation cuts follow from a one-shot tail at the last
live cut. There is no locality constraint on the residual hash. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {W E F A : Type} [Fintype W] [Fintype A] [DecidableEq A]
  [Fintype F] [DecidableEq F] {r s k : ℝ} (x : W → E)

structure Front (x : W → E) (r s : ℝ) where
  live : ∀ v, W → Reg v
  read : ∀ v, r ≤ v → v ≤ s → ∀ a b, x a = x b → live v a = live v b
  trim : ∀ v w, r ≤ w → w ≤ v → v ≤ s → ∀ a b, live v a = live v b → live w a = live w b

def extendFront (g : Front x r s) (j : Table (Reg r) (bits k)) : Nested x r s k where
  live := g.live
  after := afterPort (g.live r) j
  read := g.read
  trim := g.trim
  atPort v e a b h := by
    apply (after_eq (g.live r) j e a b).mpr
    rw [h]
  later v w h hi a b e := by
    apply (after_eq (g.live r) j (h.trans hi) a b).mpr
    exact shorten _ _ (bits_mono h) ((after_eq (g.live r) j hi a b).mp e)

variable (P : Source W) (y : W → F) (G : Gate W) (R : Source A)
    (f : A → Front x r s)

def lastIndex (z : W × A) := (f z.2).live r z.1

theorem extend_codes {D L Q : ℝ}
    (gate : ∀ a v, r ≤ v → v ≤ s → G _ ((f a).live v))
    (live : ∀ v, r ≤ v → v ≤ s → v-L ≤ avg R (fun a => H P ((f a).live v)))
    (gain : r-k-D ≤ avg R (fun a => H P ((f a).live r) - cond P ((f a).live r) y))
    (tail : plus (cross P R) (fun z => k - ci (cross P R) (lastIndex x f)
      (firstY y &ₘ Prod.snd) z) + 2*log 2 ≤ Q) :
    gateCodes P x y G r s k D L Q := by
  let J := randomTable (Reg r) (bits k)
  let h := fun p : Table (Reg r) (bits k) × A => extendFront x (f p.2) p.1
  have drop (u : A → ℝ) : avg (cross J R) (fun p => u p.2) = avg R u := by
    rw [avg_cross]
    change (∑ j, J.p j * avg R u) = _
    rw [← sum_mul,J.total,one_mul]
  refine ⟨_,inferInstance,cross J R,h,⟨?_,?_,?_⟩,fun p => gate p.2⟩
  · exact fun v l b => (live v l b).trans_eq (drop _).symm
  · exact gain.trans_eq (drop _).symm
  intro v lo hi
  let M := lastIndex x f
  let b := (firstY y &ₘ (Prod.snd : W × A → A))
  have w := bit_width lo
  have q := hash_prefix (cross P R) M b (bits_mono hi)
  have d : plus (cross P R) (fun z => (bits v:ℝ)*log 2 - ci (cross P R) M b z) ≤
      plus (cross P R) (fun z => k - ci (cross P R) M b z) :=
    avg_le _ (fun _ => max_le_max (sub_le_sub (w.2.trans hi) le_rfl) le_rfl)
  have e : avg J (fun j => cond (cross P R) (readTable (bits_mono hi) j ∘ M) b) =
      avg (cross J R) (fun p => cond P ((h p).after v) y) := by
    rw [avg_cross]
    apply sum_congr rfl
    intro j _
    apply congrArg (J.p j * ·)
    change cond (cross P R) (readTable (bits_mono hi) j ∘ M) (firstY y &ₘ Prod.snd) =
      avg R (fun a => cond P ((h (j,a)).after v) y)
    rw [with_seed_cond]
    apply congrArg (avg R)
    funext a
    symm
    exact recode_cond P y _ _ (after_eq ((f a).live r) j hi)
  rw [← e]
  change plus (cross P R) (fun z => k - ci (cross P R) M b z) + 2*log 2 ≤ Q at tail
  unfold J
  linarith only [q,d,tail,w.1]

#print axioms extend_codes
end DelayedInformation.Blocks

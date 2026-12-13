import FixedPrefix
import Widths

/-! Pack the tuple by an injection. Every live state has precisely
the fibres of the separate component maps. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

namespace Widths
variable {J : Type} [Fintype J] [DecidableEq J]
    {W E : J → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    {r s : J → ℝ} {R S : ℝ} (u : Widths r s R S)
    (x : ∀ i, W i → E i) (m : ∀ i, W i → Reg (r i))
    (read : ∀ i a b, x i a = x i b → m i a = m i b)

abbrev Tables (E : J → Type) (s : J → ℝ) := ∀ i, Table (E i) (bits (s i))

def packInto {V : Type} [Fintype V] (v : ℝ) (e : Fintype.card V ≤ states v) : V ↪ Reg v :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact e))

def fields (r s : J → ℝ) (R S : ℝ) (x : ∀ i, W i → E i)
    (m : ∀ i, W i → Reg (r i)) (g : Tables E s) (v : ℝ) :=
  fun i => before (x i) (m i) (g i) (width r s R S v i)

def packLive (u : Widths r s R S) (g : Tables E s) (v : ℝ) (w : ∀ i, W i) : Reg v :=
  if h : R ≤ v ∧ v ≤ S then packInto v
    (alphabet (width r s R S v) (fun i => (u.nn i).trans (u.between h.1 h.2 i).1)
      (u.sum_bounds h.1 h.2).2) (collect (fields r s R S x m g v) w)
  else ⟨0,states_pos _⟩

variable (g : Tables E s)

omit [∀ i, Fintype (W i)] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] in
theorem pack_eq {v : ℝ} (lo : R ≤ v) (hi : v ≤ S) (w z) :
    packLive x m u g v w = packLive x m u g v z ↔
      collect (fields r s R S x m g v) w = collect (fields r s R S x m g v) z := by
  simp only [packLive,dif_pos (And.intro lo hi)]
  exact (packInto _ _).injective.eq_iff

def front (read : ∀ i a b, x i a = x i b → m i a = m i b)
    (u : Widths r s R S) (g : Tables E s) : Front (collect x) R S where
  live := packLive x m u g
  read v lo hi a b e := by
    rw [pack_eq u x m g lo hi]
    funext i
    obtain ⟨l,h⟩ := u.between lo hi i
    have k : x i (a i) = x i (b i) := congrFun e i
    exact (before_eq (x i) (m i) (g i) l h _ _).mpr ⟨by rw [k],read i _ _ k⟩
  trim v w lo h hi a b e := by
    rw [pack_eq u x m g (lo.trans h) hi] at e
    rw [pack_eq u x m g lo (h.trans hi)]
    funext i
    obtain ⟨l,t⟩ := u.between lo (h.trans hi) i
    obtain ⟨p,q⟩ := (before_eq (x i) (m i) (g i) (u.between (lo.trans h) hi i).1
      (u.between (lo.trans h) hi i).2 (a i) (b i)).mp (congrFun e i)
    exact (before_eq (x i) (m i) (g i) l t _ _).mpr
      ⟨shorten _ _ (Nat.sub_le_sub_right (bits_mono (u.mono lo h hi i)) _) p,q⟩

omit [∀ i, Fintype (W i)] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] in
theorem fields_last (h : R ≤ S) (a b : ∀ i, W i) :
    packLive x m u g R a = packLive x m u g R b ↔ collect m a = collect m b := by
  rw [pack_eq u x m g le_rfl h]
  simp only [collect,fields,funext_iff]
  apply forall_congr'
  intro i
  have atR (v : ℝ) (e : v = r i) :
      before (x i) (m i) (g i) v (a i) = before (x i) (m i) (g i) v (b i) ↔
        m i (a i) = m i (b i) := by
    subst v
    exact endpoint_eq (x i) (m i) (g i) (u.le i) _ _
  exact atR _ (congrFun endpoint i)

end Widths
end DelayedInformation.Blocks

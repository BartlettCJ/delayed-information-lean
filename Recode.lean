import Moments

/-! Changing the output types without changing either information coordinate. -/
noncomputable section
open Finset
namespace DelayedInformation

variable {A B D : Type}

/-- Inject the used labels and pad the remaining output cells by zero. -/
structure Recode (k : A → B → ℝ) (l : A → D → ℝ) where
  s : Finset B
  e : B → D
  inj : ∀ v ∈ s, ∀ w ∈ s, e v = e w → v = w
  keep : ∀ v ∈ s, ∀ a, l a (e v) = k a v
  old : ∀ v, v ∉ s → ∀ a, k a v = 0
  new : ∀ w, (∀ v ∈ s, e v ≠ w) → ∀ a, l a w = 0

theorem recode_exists [Fintype D] [Nonempty D] {k : A → B → ℝ}
    (h : small k (Fintype.card D)) : ∃ l : A → D → ℝ, Nonempty (Recode k l) := by
  classical
  obtain ⟨s,sz,old⟩ := h
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card s ≤ Fintype.card D by simpa using sz)
  let e (v : B) := if h : v ∈ s then emb ⟨v,h⟩ else Classical.arbitrary D
  have inj (v) (hv : v ∈ s) (w) (hw : w ∈ s) (eq : e v = e w) : v = w := by
    simp only [e,dif_pos hv,dif_pos hw] at eq
    exact congrArg Subtype.val (emb.injective eq)
  let p (w : D) := ∃ v ∈ s, e v = w
  let l (a : A) (w : D) := if h : p w then k a h.choose else 0
  refine ⟨l,⟨s,e,inj,?_,old,?_⟩⟩
  · intro v hv a
    have h : p (e v) := ⟨v,hv,rfl⟩
    dsimp only [l]
    rw [dif_pos h, inj _ h.choose_spec.1 _ hv h.choose_spec.2]
  · intro w hw a
    have hn : ¬p w := fun ⟨v,hv,he⟩ => hw v hv he
    simp [l,hn]

variable [Fintype B] [Fintype D] {k : A → B → ℝ} {l : A → D → ℝ}

theorem Recode.sum (r : Recode k l) (C : (A → ℝ) → ℝ) (hz : C (fun _ => 0) = 0) :
    columns C k = columns C l := by
  classical
  unfold columns
  have a (v) (hv : v ∉ r.s) : C (fun x => k x v) = 0 := by
    rw [funext (r.old v hv), hz]
  have b (w) (hw : w ∉ r.s.image r.e) : C (fun x => l x w) = 0 := by
    rw [funext (r.new w (fun v hv he => hw (mem_image.mpr ⟨v,hv,he⟩))), hz]
  rw [← sum_subset (subset_univ r.s) (fun v _ hv => a v hv),
    ← sum_subset (subset_univ (r.s.image r.e)) (fun w _ hw => b w hw)]
  rw [sum_image (show Set.InjOn r.e ↑r.s from fun v hv w hw => r.inj v hv w hw)]
  exact sum_congr rfl fun v hv => congrArg C (funext (r.keep v hv)).symm

theorem Recode.stoch (r : Recode k l) (hk : Stoch k) : Stoch l := by
  intro a
  constructor
  · intro w
    by_cases e : ∃ v ∈ r.s, r.e v = w
    · obtain ⟨v,hv,rfl⟩ := e
      rw [r.keep _ hv]
      exact (hk a).1 v
    · push_neg at e
      rw [r.new _ e]
  · exact (r.sum (fun g => g a) rfl).symm.trans (hk a).2

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X V W : ι → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]
variable {K : Family X V} {L : Family X W}

def recodeProduct (r : ∀ i, Recode (K i) (L i)) : Recode (together K) (together L) := by
  classical
  let s := univ.filter fun u : ∀ i, V i => ∀ i, u i ∈ (r i).s
  let e := fun (u : ∀ i, V i) (i : ι) => (r i).e (u i)
  have hs (u) : u ∈ s ↔ ∀ i, u i ∈ (r i).s := by simp [s]
  refine ⟨s,e,?_,?_,?_,?_⟩
  · intro v hv w hw he
    exact funext fun i => (r i).inj _ ((hs _).mp hv i) _ ((hs _).mp hw i) (congrFun he i)
  · intro v hv x
    exact prod_congr rfl fun i _ => (r i).keep _ ((hs _).mp hv i) (x i)
  · intro v hv x
    rw [hs] at hv
    push_neg at hv
    obtain ⟨i,hi⟩ := hv
    exact prod_eq_zero (mem_univ i) ((r i).old _ hi (x i))
  · intro w hw x
    have ne : ¬ ∀ i, ∃ v ∈ (r i).s, (r i).e v = w i := by
      intro yes
      choose v hv he using yes
      exact hw v ((hs _).mpr hv) (funext he)
    push_neg at ne
    obtain ⟨i,hi⟩ := ne
    exact prod_eq_zero (mem_univ i) ((r i).new _ hi (x i))

theorem recode_pt [Fintype A] {Y : Type} [Fintype Y] [DecidableEq Y]
    (P : Source A) (f : A → Y) (r : Recode k l) : pt P f k = pt P f l := by
  have hz (C : (A → ℝ) → ℝ) (hc : degreeOne C) : C (fun _ => 0) = 0 := by
    simpa using hc 0 (fun _ => 0)
  unfold pt value
  rw [cost_cols,cost_cols,res_cols,res_cols,r.sum _ (hz _ (homogeneous_cost P)),
    r.sum _ (hz _ (homogeneous_res P f))]

end DelayedInformation

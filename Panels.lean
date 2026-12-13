import CoordinateKernel
import Budget
import IndexBounds

/-! Chain terms for an ordered family of heterogeneous jobs. -/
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

def panelAt (s : Finset ι) (i : ι) (u : Ω i) := if i ∈ s then some (x i u) else none
def panel (s : Finset ι) := collect (panelAt x s)
def prior (i : ι) := univ.filter (fun j => j < i)
def complete (Ω : ι → Type) := fun i => (id : Ω i → Ω i)

omit [Fintype ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem panel_eq (s : Finset ι) (u v : ∀ i, Ω i) :
    panel x s u = panel x s v ↔ ∀ j ∈ s, x j (u j) = x j (v j) := by
  constructor
  · intro h j hj
    simpa [panel,collect,panelAt,hj] using congrFun h j
  intro h
  funext j
  by_cases a : j ∈ s
  · simp [panel,collect,panelAt,a,h j a]
  simp [panel,collect,panelAt,a]

def delta (i : ι) := cond (independent P) g (panel x (prior i)) -
  cond (independent P) g (panel x (insert i (prior i)))

def jobCoord (i : ι) : Coordinate (independent P) (P i) where
  read z := z i
  put z v := Function.update z i v
  read_put _ _ := Function.update_self _ _ _
  average := fresh P i

omit [∀ i, DecidableEq (Ω i)] in
theorem delta_info (i : ι) : delta P x g i = H (P i) (x i) -
    cond (independent P) ((x i) ∘ (jobCoord P i).read) (g &ₘ panel x (prior i)) := by
  have fix (w v) : panel x (prior i) ((jobCoord P i).put w v) = panel x (prior i) w := by
    rw [panel_eq]
    intro j hj
    have e : j ≠ i := (mem_filter.mp hj).2.ne
    simp [jobCoord,e]
  rw [← increment (jobCoord P i) g _ _ fix,delta]
  congr 1
  apply cond_equiv
  intro z w
  simp only [panel_eq,forall_mem_insert,finer,pair,Prod.mk.injEq,Function.comp_apply,jobCoord]

omit [∀ i, DecidableEq (Ω i)] in
theorem delta_nn (i : ι) : 0 ≤ delta P x g i := by
  apply sub_nonneg.mpr
  apply cond_refine
  simp only [panel_eq,forall_mem_insert]
  exact fun _ _ e => e.2

omit [∀ i, DecidableEq (Ω i)] in
theorem delta_le (i : ι) (h : ∀ u v, f u = f v → panel x (prior i) u = panel x (prior i) v →
    g u = g v) : delta P x g i ≤ delta P x f i := by
  rw [delta_info,delta_info]
  apply sub_le_sub_left
  apply cond_refine
  simp only [pair,Prod.mk.injEq]
  exact fun u v e => ⟨h u v e.1 e.2,e.2⟩

omit [∀ i, DecidableEq (Ω i)] in
theorem panel_chain (s : Finset ι) (down : ∀ i ∈ s, ∀ j, j < i → j ∈ s) :
    ∑ i ∈ s, delta P x g i = H (independent P) g - cond (independent P) g (panel x s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · subst s
      have eq : cond (independent P) g (panel x ∅) = H (independent P) g := by
        rw [← cond_const _ g ()]
        apply cond_equiv
        simp [panel_eq]
      rw [eq,sum_empty,sub_self]
    let i := s.max' ne
    have a : i ∈ s := max'_mem _ _
    have eq : s.erase i = prior i := by
      ext j
      simp only [mem_erase,prior,mem_filter,mem_univ,true_and]
      exact ⟨fun e => lt_of_le_of_ne (le_max' _ _ e.2) e.1,
        fun e => ⟨e.ne,down i a _ e⟩⟩
    have u := ih _ (erase_ssubset a) (by
      rw [eq]
      simp only [prior,mem_filter,mem_univ,true_and]
      exact fun _ h _ e => e.trans h)
    rw [← add_sum_erase _ _ a,u,eq,delta,← eq,insert_erase a]
    ring
end DelayedInformation.Blocks

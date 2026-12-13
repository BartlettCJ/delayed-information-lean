import Boundary
import Rows

/-! A separate encoder is an actual family of row-stochastic matrices. -/
noncomputable section
open Finset Real
namespace DelayedInformation

variable {ι Y : Type} [Fintype ι] [DecidableEq ι]
variable {X V : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (V i)]

abbrev Family (X V : ι → Type) := ∀ i, X i → V i → ℝ

def legal (K : Family X V) : Prop := ∀ i, Stoch (K i)

def together (K : Family X V) (x : ∀ i, X i) (u : ∀ i, V i) : ℝ :=
  ∏ i, K i (x i) (u i)

variable (K : Family X V) (hk : legal K)
include hk

omit [∀ i, Fintype (X i)] in
theorem joint_kernel : Stoch (together K) := by
  intro x
  constructor
  · exact fun u => prod_nonneg fun i _ => (hk i (x i)).1 (u i)
  · unfold together
    rw [← Fintype.prod_sum (fun i u => K i (x i) u)]
    exact prod_eq_one fun i _ => (hk i (x i)).2

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
theorem support_product (x : ∀ i, X i) (u : ∀ i, V i) :
    0 < together K x u ↔ allows (fun i a v => 0 < K i a v) x u := by
  constructor
  · intro h i
    rcases ((hk i (x i)).1 (u i)).eq_or_lt with he|hlt
    · exact (h.ne' (prod_eq_zero (mem_univ i) he.symm)).elim
    exact hlt
  · exact fun h => prod_pos (fun i _ => h i)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] in
theorem live_kernel (i : ι) (a : X i) : ∃ v, 0 < K i a v := by
  by_contra! h
  have hz : ∑ v, K i a v ≤ 0 := sum_nonpos (fun v _ => h v)
  rw [(hk i a).2] at hz
  exact (not_le_of_gt one_pos) hz

omit [∀ i, Fintype (X i)] in
theorem equal_factors (x z : ∀ i, X i) (e : together K x = together K z)
    (i : ι) : K i (x i) = K i (z i) := by
  choose u hu using fun j => live_kernel K hk j (x j)
  let w (a : ∀ j, X j) := ∏ j ∈ univ.erase i, K j (a j) (u j)
  have h (a : ∀ j, X j) (v : V i) :
      together K a (Function.update u i v) = K i (a i) v * w a := by
    unfold together
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  have q (v : V i) : K i (x i) v * w x = K i (z i) v * w z := by
    rw [← h, ← h, e]
  have eq := sum_congr (s₁ := univ) rfl fun v _ => q v
  rw [← sum_mul, ← sum_mul, (hk i (x i)).2, (hk i (z i)).2, one_mul, one_mul] at eq
  have hp : 0 < w x := prod_pos fun j _ => hu j
  exact funext fun v => mul_right_cancel₀ hp.ne' (by rw [q v, eq])

omit hk

variable (f : (∀ i, X i) → Y)
variable [∀ i, Nonempty (X i)]

/-- Choose a representative letter so that the labels fit the original alphabets. -/
def nameOf {A B : Type} [Nonempty A] (g : A → B) (a : A) := Function.invFun g (g a)

theorem name_iff {A B : Type} [Nonempty A] (g : A → B) (a b : A) :
    nameOf g a = nameOf g b ↔ g a = g b := by
  constructor
  · intro h
    have ha : g (nameOf g a) = g a := Function.invFun_eq ⟨a,rfl⟩
    have hb : g (nameOf g b) = g b := Function.invFun_eq ⟨b,rfl⟩
    exact ha.symm.trans ((congrArg g h).trans hb)
  · intro e
    unfold nameOf
    rw [e]

def part (i : ι) : X i → X i := nameOf (Relation.EqvGen (link f i))
def row (i : ι) : X i → X i :=
  nameOf (fun a (x : ∀ i, X i) => f (Function.update x i a))

def labels (g : ∀ i, X i → X i) (x : ∀ i, X i) : ∀ i, X i := fun i => g i (x i)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] in
theorem part_iff (i : ι) (a b : X i) :
    part f i a = part f i b ↔ Relation.EqvGen (link f i) a b := by
  rw [part, name_iff]
  constructor
  · intro h
    have r : Relation.EqvGen (link f i) b b := .refl _
    exact (Iff.of_eq (congrFun h b)).mpr r
  · intro h
    funext t
    exact propext ⟨fun e => .trans _ _ _ (.symm _ _ h) e, fun e => .trans _ _ _ h e⟩

omit [Fintype ι] [∀ i, Fintype (X i)] in
theorem row_iff (i : ι) (a b : X i) :
    row f i a = row f i b ↔ sameRow f i a b := by
  rw [row, name_iff]
  exact funext_iff

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] in
theorem part_factors (x z : ∀ i, X i) (e : f x = f z) :
    labels (part f) x = labels (part f) z :=
  funext fun i => (part_iff f i _ _).mpr (.rel _ _ ⟨x,z,rfl,rfl,e⟩)

omit [∀ i, Fintype (X i)] in
theorem row_factors (x z : ∀ i, X i) (e : labels (row f) x = labels (row f) z) :
    f x = f z := by
  let R := fun i (a v : X i) => row f i a = v
  have h : recoverable f R := (row_criterion f R (fun i a => ⟨_,rfl⟩)).mpr
    (fun i a b _ ha hb => (row_iff f i a b).mp (ha.trans hb.symm))
  exact h x z (labels (row f) z) (fun i => congrFun e i) (fun _ => rfl)

include hk

omit [∀ i, Fintype (X i)] in
theorem common_flat (flat : Flat f (together K)) :
    Flat (labels (part f)) (together K) := by
  intro x z e
  funext u
  exact prod_congr rfl fun i _ => by
    have h : ∀ a b, f a = f b → K i (a i) = K i (b i) :=
      fun a b eq => equal_factors K hk a b (flat a b eq) i
    exact congrFun ((component_criterion f i (K i)).mp h _ _
      ((part_iff f i _ _).mp (congrFun e i))) (u i)

omit [∀ i, Fintype (X i)] in
theorem rows_read (reads : Reads f (together K)) :
    Reads (labels (row f)) (together K) := by
  let R := fun i a v => 0 < K i a v
  have h : recoverable f R := fun x z u hx hz =>
    reads x z u ((support_product K hk x u).mpr hx) ((support_product K hk z u).mpr hz)
  intro x z u hx hz
  exact funext fun i => (row_iff f i _ _).mpr
    ((row_criterion f R (live_kernel K hk)).mp h i _ _ (u i)
      ((support_product K hk x u).mp hx i) ((support_product K hk z u).mp hz i))

end DelayedInformation

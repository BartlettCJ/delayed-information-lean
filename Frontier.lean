import Product
import Region

/-! Exact thresholds for optimised prediction, with arbitrary finite time sharing. -/
noncomputable section
open Finset Real
namespace DelayedInformation

variable {A B Y : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y]

def code (g : A → B) (x : A) (u : B) : ℝ := if g x = u then 1 else 0

omit [Fintype A] in
theorem code_ok (g : A → B) : Stoch (code g) := by
  intro x
  exact ⟨fun u => by simp [code]; split <;> norm_num, by simp [code]⟩

omit [Fintype A] [Fintype B] in
theorem code_pos (g : A → B) (x : A) (u : B) :
    0 < code g x u ↔ g x = u := by
  by_cases h : g x = u <;> simp [code, h]

def pt (P : Source A) (f : A → Y) {D : Type} [Fintype D] (K : A → D → ℝ) : Point :=
  (rate P K, value P f K)

theorem code_rate (P : Source A) (g : A → B) : rate P (code g) = H P g := by
  have a := dataProcessing P g (code g) (code_ok g)
  have b := saturation P g (code g) (code_ok g)
  have c : Flat g (code g) := by
    intro x z hx
    funext u
    simp only [code, hx]
  have d : Reads g (code g) := fun x z u hx hz =>
    ((code_pos g x u).mp hx).trans ((code_pos g z u).mp hz).symm
  exact (a.2.mpr c).symm.trans (b.2.mpr d)

theorem code_zero (P : Source A) (f : A → Y) (b : B) :
    pt P f (code (fun _ => b)) = (0,0) := by
  let g := fun (_ : A) => b
  have e : rate P (code g) = 0 := by
    rw [code_rate]
    apply sum_eq_zero
    intro y _
    by_cases he : b = y
    · simp [mass, cell, g, he, P.total]
    · simp [mass, cell, g, he]
  have q := (dataProcessing P f (code g) (code_ok g)).2.mpr (fun _ _ _ => rfl)
  exact Prod.ext e (q.trans e)

def jointSet (P : Source A) (f : A → Y) : Set Point :=
  {p | ∃ (D : Type) (_inst : Fintype D) (K : A → D → ℝ), Stoch K ∧ pt P f K = p}

theorem joint_formula (P : Source A) (f : A → Y) {R : ℝ} (hr : 0 ≤ R) :
    best (jointSet P f) R = min R (H P f) := by
  have z : (0,0) ∈ jointSet P f := ⟨Unit, inferInstance, _, code_ok _, code_zero P f ()⟩
  have h : (H P f,H P f) ∈ jointSet P f := by
    refine ⟨Y, inferInstance, code f, code_ok f, Prod.ext (code_rate P f) ?_⟩
    exact (saturation P f (code f) (code_ok f)).2.mpr fun x y u a b =>
      ((code_pos f x u).mp a).trans ((code_pos f y u).mp b).symm
  have s : ∀ p ∈ jointSet P f, sides (H P f) p := by
    rintro _ ⟨D,inst,K,hk,rfl⟩
    exact ⟨(dataProcessing P f K hk).1,(saturation P f K hk).1⟩
  apply le_antisymm (best_le z s hr)
  rcases le_total R (H P f) with e|e
  · rw [min_eq_left e]
    exact lower_best s le_rfl (diagonal z h hr e)
  · rw [min_eq_right e]
    exact lower_best s e (subset_convexHull ℝ _ h)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X V : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (V i)]
variable (P : Source (∀ i, X i)) (f : (∀ i, X i) → Y)

def sepSet (V : ι → Type) [∀ i, Fintype (V i)] : Set Point :=
  (fun K : Family X V => pt P f (together K)) '' {K | legal K}

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] in
theorem compact_legal : IsCompact {K : Family X V | legal K} := by
  have closed : IsClosed {K : Family X V | legal K} := by
    simp only [legal, Stoch, Set.setOf_forall, Set.setOf_and]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro x
    exact IsClosed.inter (isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop))
      (isClosed_eq (by fun_prop) continuous_const)
  refine (isCompact_Icc (a := (0 : Family X V)) (b := 1)).of_isClosed_subset closed ?_
  intro K hk
  constructor
  · exact fun i x => (hk i x).1
  · intro i x v
    change K i x v ≤ (1 : ℝ)
    rw [← (hk i x).2]
    exact single_le_sum (fun u _ => (hk i x).1 u) (mem_univ v)

theorem compact_sep : IsCompact (sepSet P f V) := by
  apply compact_legal.image
  unfold pt rate value residual H joint out together
  fun_prop

variable [∀ i, DecidableEq (V i)] (emb : ∀ i, X i ↪ V i)
def embedTuple (g : ∀ i, X i → X i) (x : ∀ i, X i) : ∀ i, V i :=
  fun i => emb i (g i (x i))

theorem send (g : ∀ i, X i → X i) :
    pt P f (code (embedTuple emb g)) ∈ sepSet P f V := by
  refine ⟨fun i => code (fun a => emb i (g i a)), fun i => code_ok _, ?_⟩
  apply congrArg (pt P f)
  funext x u
  simp only [together, code, Fintype.prod_boole, embedTuple, funext_iff]

variable [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
def low := H P (labels (part f))
def high := H P (labels (row f))

omit [∀ i, Nonempty (X i)] in
theorem send_rate (g : ∀ i, X i → X i) :
    rate P (code (embedTuple emb g)) = H P (labels g) := by
  have eq (x z : ∀ i, X i) : embedTuple emb g x = embedTuple emb g z ↔ labels g x = labels g z :=
    ⟨fun e => funext fun i => (emb i).injective (congrFun e i),
     fun e => funext fun i => congrArg (emb i) (congrFun e i)⟩
  let K := code (embedTuple emb g)
  have e := (dataProcessing P (labels g) K (code_ok _)).2.mpr (by
    intro x z h
    funext u
    simp only [K, code, (eq x z).mpr h])
  have d := (saturation P (labels g) K (code_ok _)).2.mpr (by
    intro x z u hx hz
    exact (eq x z).mp (((code_pos _ _ _).mp hx).trans ((code_pos _ _ _).mp hz).symm))
  exact e.symm.trans d

include emb in
theorem frontier {R : ℝ} (hr : 0 ≤ R) :
    best (sepSet P f V) R < best (jointSet P f) R ↔ low P f < R ∧ R < high P f := by
  rw [joint_formula P f hr]
  apply open_interval (compact_sep P f)
  · let x : ∀ i, X i := fun _ => Classical.arbitrary _
    have m := send P f emb (fun i _ => x i)
    exact (code_zero P f (fun i => emb i (x i))) ▸ m
  · have m := send P f emb (part f)
    have r := send_rate P emb (part f)
    have e := (dataProcessing P f _ (code_ok (embedTuple emb (part f)))).2.mpr (by
      intro x z he
      have en : embedTuple emb (part f) x = embedTuple emb (part f) z :=
        funext fun i => congrArg (emb i) (congrFun (part_factors f x z he) i)
      funext u
      simp only [code, en])
    unfold pt at m
    rw [e,r] at m
    exact m
  · have m := send P f emb (row f)
    have r := send_rate P emb (row f)
    have e := (saturation P f _ (code_ok (embedTuple emb (row f)))).2.mpr (by
      intro x z u hx hz
      have eq := ((code_pos _ _ _).mp hx).trans ((code_pos _ _ _).mp hz).symm
      exact row_factors f x z (funext fun i => (emb i).injective (congrFun eq i)))
    unfold pt at m
    rw [e,r] at m
    exact m
  · rintro _ ⟨K,hk,rfl⟩
    exact ⟨(dataProcessing P f _ (joint_kernel K hk)).1,(saturation P f _ (joint_kernel K hk)).1⟩
  · rintro _ ⟨K,hk,rfl⟩ h
    have s := joint_kernel K hk
    have flat := common_flat K hk f ((dataProcessing P f _ s).2.mp h)
    exact ((dataProcessing P _ _ s).2.mpr flat).symm.le.trans (saturation P _ _ s).1
  · rintro _ ⟨K,hk,rfl⟩ h
    have s := joint_kernel K hk
    have rd := rows_read K hk f ((saturation P f _ s).2.mp h)
    exact ((saturation P _ _ s).2.mpr rd).symm.le.trans (dataProcessing P _ _ s).1
  · exact hr

#print axioms frontier
end DelayedInformation

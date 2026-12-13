import FixDesign

/-! Conditional laws at one position. Resampling gives the kernel and
the two information coordinates simultaneously. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω X Y M D U : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype M] [DecidableEq M]
    [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U]
variable {P : Source X} {W : Source Ω} (C : Coordinate W P) (g : Ω → U)

def atKernel (x : X) (u : U) := mass W (fun w => g (C.put w x)) u

omit [DecidableEq X] in
theorem at_legal : Stoch (atKernel C g) := fun _ =>
  ⟨mass_nonneg _ _,mass_total _ _⟩

omit [DecidableEq X] in
theorem at_value (y : X → Y) :
    value P y (atKernel C g) = H P y - cond W (y ∘ C.read) g := by
  have eq (v : Y) (u : U) :
      DelayedInformation.joint P y (atKernel C g) v u = mass W (y ∘ C.read &ₘ g) (v,u) := by
    let h := fun w => if y (C.read w) = v ∧ g w = u then (1:ℝ) else 0
    have e := C.average h
    simp only [h,C.read_put,mul_ite,mul_one,mul_zero] at e
    conv_lhs at e =>
      arg 2
      ext w
      rw [mul_sum]
    rw [sum_comm] at e
    simp only [DelayedInformation.joint,atKernel,mass,cell,sum_filter,Function.comp_apply,pair,
      Prod.mk.injEq]
    rw [← e]
    apply sum_congr rfl
    intro x _
    by_cases p : y x = v
    · simp [p,mul_sum,mul_ite,mul_comm]
    · simp [p]
  have marg (u) : out P (atKernel C g) u = mass W g u := by
    rw [← colSum P y,← pair_sum W (y ∘ C.read) g]
    exact sum_congr rfl fun v _ => eq v u
  simp only [value,residual,cond,H,Fintype.sum_prod_type,eq,marg]

theorem at_rate :
    rate P (atKernel C g) = H P id - cond W C.read g := by
  rw [← id_value P _ (at_legal C g),at_value]
  rfl

omit [Fintype U] [DecidableEq U] [DecidableEq X] in
theorem increment (m : Ω → M) (d : Ω → D) (y : X → Y)
    (fix : ∀ w v, d (C.put w v) = d w) :
    cond W m d - cond W m (finer C d y) = H P y - cond W (y ∘ C.read) (m &ₘ d) := by
  rw [finer,swap_cond W (y ∘ C.read) m d]
  have h : cond W (y ∘ C.read) d = H P y := by
    rw [cond,show H W (y ∘ C.read &ₘ d) = H P y + H W d from factor_entropy C d y fix,
      add_sub_cancel_right]
  rw [h]

variable {I : Type} [Fintype I] [DecidableEq I] (a : I → Ω → X)

def seen (s : Finset I) (y : X → Y) (w : Ω) (j : I) : Option Y :=
  if j ∈ s then some (y (a j w)) else none

omit [Fintype Y] [DecidableEq Y] [DecidableEq X] [Fintype I] [Fintype X] [Fintype Ω] in
theorem seen_eq (s : Finset I) (y : X → Y) (x z : Ω) :
    seen a s y x = seen a s y z ↔ ∀ j ∈ s, y (a j x) = y (a j z) := by
  constructor
  · intro h j hj
    simpa [seen,hj] using congrFun h j
  · intro h
    funext j
    by_cases e : j ∈ s
    · simp [seen,e,h _ e]
    simp [seen,e]

omit [DecidableEq X] in
theorem seen_step (m : Ω → M) (s : Finset I) (k : I) (y : X → Y) (e : a k = C.read) :
    cond W m (seen a (insert k s) y) = cond W m (finer C (seen a s y) y) := by
  apply cond_equiv
  intro x z
  simp only [finer,pair,Function.comp_apply,Prod.mk.injEq,seen_eq,forall_mem_insert,e]

#print axioms at_value
end DelayedInformation.Blocks

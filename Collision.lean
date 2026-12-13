import Pack

/-! A deterministic residual code with an exact collision bound.
The set A consists of light atoms. Every other atom gets its own state. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
variable (P : Source Ω) (A : Finset Ω) {k : ℕ}

abbrev Cells (A : Finset Ω) (k : ℕ) := (↥(Aᶜ) ⊕ Fin k)

def isolate (g : Ω → Fin k) (x : Ω) : Cells A k :=
  if hx : x ∈ A then .inr (g x) else .inl ⟨x,mem_compl.mpr hx⟩

theorem atom_mass (x : Ω) : mass P id x = P.p x := by
  simp [mass,cell,sum_filter]

theorem isolated (g : Ω → Fin k) (x : Ω) (h : x ∉ A) :
    mass P (isolate A g) (isolate A g x) = P.p x := by
  have e : cell (isolate A g) (isolate A g x) = {x} := by
    ext z
    rw [mem_cell,mem_singleton]
    by_cases hz : z ∈ A
    · have ne : z ≠ x := fun r => h (r ▸ hz)
      simp [isolate,h,hz,ne]
    simp [isolate,h,hz]
  rw [mass,e,sum_singleton]

theorem mass_light (g : Ω → Fin k) :
    ∑ v, mass P (isolate A g) (.inr v) = ∑ x ∈ A, P.p x := by
  simp only [mass,cell,sum_filter]
  rw [sum_comm]
  conv_rhs => rw [← univ_inter A, ← filter_mem_eq_inter, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ A <;> simp [isolate,h]

theorem optimal_moves (hk : 0 < k) :
    ∃ g : Ω → Fin k, ∀ x ∈ A,
      (k:ℝ) * mass P (isolate A g) (isolate A g x) ≤
        (∑ u ∈ A, P.p u) + ((k:ℝ)-1) * P.p x := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨g,_,best⟩ := exists_min_image univ
    (fun g : Ω → Fin k => ∑ w, mass P (isolate A g) w ^ 2) univ_nonempty
  refine ⟨g,fun x hx => ?_⟩
  let b := mass P (isolate A g)
  have single (v : Fin k) :
      b (isolate A g x) ≤ b (.inr v) + P.p x - if g x = v then P.p x else 0 := by
    have u : isolate A g x = .inr (g x) := dif_pos hx
    by_cases eq : g x = v
    · rw [if_pos eq,u,eq,add_sub_cancel_right]
    rw [if_neg eq,sub_zero]
    have replace : isolate A (Function.update g x v) =
        Function.update (isolate A g) x (.inr v) := by
      funext z
      by_cases a : z = x
      · subst z; simp [isolate,hx]
      simp [isolate,Function.update_of_ne a]
    have h := best (Function.update g x v) (mem_univ _)
    have m := move_cost P id (isolate A g) x (.inr v) (by simp [u,eq])
    simp only [Function.comp_id,atom_mass] at m
    rw [replace,m] at h
    apply (mul_le_mul_iff_of_pos_right (P.pos x)).mp
    unfold b
    linarith only [h]
  have m := sum_le_sum (s:=univ) fun v _ => single v
  unfold b at m
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_sub_distrib,
    sum_add_distrib,mass_light,Fintype.sum_ite_eq] at m
  linarith only [m]

theorem collision (hk : 0 < k) :
    ∃ g : Ω → Fin k,
      (∑ x ∈ A, P.p x * mass P (isolate A g) (isolate A g x)) ≤
        (∑ x ∈ A, P.p x)^2 / k + (1 - 1/(k:ℝ)) * ∑ x ∈ A, (P.p x)^2 := by
  obtain ⟨g,h⟩ := optimal_moves P A hk
  refine ⟨g,?_⟩
  have step (x : Ω) (hx : x ∈ A) :
      (k:ℝ) * (P.p x * mass P (isolate A g) (isolate A g x)) ≤
      P.p x * (∑ u ∈ A, P.p u) + ((k:ℝ)-1) * (P.p x)^2 := by
    linarith only [mul_le_mul_of_nonneg_left (h x hx) (P.pos x).le]
  have e := sum_le_sum step
  rw [← mul_sum,sum_add_distrib,← sum_mul,← mul_sum] at e
  have pos : (0:ℝ) < k := by exact_mod_cast hk
  apply (mul_le_mul_iff_of_pos_left pos).mp
  rw [mul_add,mul_div_cancel₀ _ pos.ne',← mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ pos.ne',sq]
  exact e

#print axioms collision
end DelayedInformation.Blocks

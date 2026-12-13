import LocalContraction

/-! Conditioning on more data from other coordinates can only increase
the incremental information contributed by an independent letter. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω S M D E A : Type} [Fintype Ω] [Fintype S] [DecidableEq S]
variable [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D]
variable [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
variable {W : Source Ω} {P : Source S} (X : Coordinate W P) (m : Ω → M) (d : Ω → D)

theorem cond_equiv (e : Ω → E) (eq : ∀ x z, d x = d z ↔ e x = e z) :
    cond W m d = cond W m e :=
  le_antisymm (cond_refine W m e d (fun x z => (eq x z).mp))
    (cond_refine W m d e (fun x z => (eq x z).mpr))

omit [DecidableEq S] [Fintype A] [Fintype D] in
theorem factor_mass (a : S → A) (fix : ∀ w v, d (X.put w v) = d w) (u : A) (z : D) :
    mass W (finer X d a) (u,z) = mass P a u * mass W d z := by
  let g := fun w => if (finer X d a) w = (u,z) then 1 else (0 : ℝ)
  have h : mass W (finer X d a) (u,z) = ∑ w, W.p w * g w := by
    simp only [mass,cell,sum_filter,g,mul_ite,mul_one,mul_zero]
  have hz : mass W d z = ∑ w, if d w = z then W.p w else 0 := by
    rw [mass,cell,sum_filter]
  rw [h,← X.average g,hz,mul_sum]
  apply sum_congr rfl
  intro w _
  by_cases e : d w = z
  · simp [g,finer,pair,X.read_put,fix,e,mass,cell,sum_filter,mul_ite,mul_comm]
  · simp [g,finer,pair,X.read_put,fix,e]

omit [DecidableEq S] in
theorem factor_entropy (a : S → A) (fix : ∀ w v, d (X.put w v) = d w) :
    H W (finer X d a) = H P a + H W d := by
  unfold H
  rw [Fintype.sum_prod_type]
  simp_rw [factor_mass X d a fix,negMulLog_mul]
  simp only [sum_add_distrib,← sum_mul,← mul_sum,mass_total,one_mul,mul_one]

theorem cond_independent (a : S → A) (fix : ∀ w v, d (X.put w v) = d w) :
    cond W X.read (finer X d a) = cond P id a := by
  have eq : H W (X.read &ₘ finer X d a) = H W (finer X d (id &ₘ a)) := by
    apply sameH
    simp [pair,finer,and_assoc]
  rw [cond,eq,factor_entropy X d _ fix,factor_entropy X d _ fix,cond]
  ring

theorem exchange (a : S → A) :
    cond W m (finer X d a) - cond W m (full X d) =
    cond W X.read (finer X d a) - cond W X.read (m &ₘ finer X d a) := by
  have e := chain W X.read m (finer X d a)
  have r := chain W m X.read (finer X d a)
  have u : cond W (X.read &ₘ m) (finer X d a) = cond W (m &ₘ X.read) (finer X d a) := by
    unfold cond
    congr 1
    apply sameH
    simp [pair,and_comm]
  have he : cond W m (X.read &ₘ finer X d a) = cond W m (full X d) :=
    cond_equiv _ _ _ (by
      simp only [pair,finer,full,Function.comp_apply,Prod.mk.injEq]
      exact fun _ _ => ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,congrArg a h.1,h.2⟩⟩)
  linarith

theorem refine_excess (e : Ω → E) (a : S → A)
    (fix : ∀ w v, d (X.put w v) = d w) (fix' : ∀ w v, e (X.put w v) = e w)
    (rel : ∀ w z, e w = e z → d w = d z) :
    cond W m (finer X d a) - cond W m (full X d) ≤
    cond W m (finer X e a) - cond W m (full X e) := by
  rw [exchange,exchange,cond_independent X d _ fix,cond_independent X e _ fix']
  apply sub_le_sub_left
  apply cond_refine
  simp only [pair,finer,Function.comp_apply,Prod.mk.injEq]
  exact fun x z h => ⟨h.1,h.2.1,rel x z h.2.2⟩

#print axioms refine_excess
end DelayedInformation.Blocks

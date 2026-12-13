import Operational

/-! Terminal compression. The converse allows the states before the final
summary to use any finite alphabet. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω E Y A B M D : Type} [Fintype Ω] [Fintype E] [DecidableEq E]
variable [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
variable [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq M]
variable {W : Source Ω} {P : Source E} (X : Coordinate W P) (y : Ω → Y)

theorem fresh_bound (m : Ω → M) (fix : ∀ w v, y (X.put w v) = y w)
    (d : ℝ) (h : ∀ w, d ≤ cond P id (fun v => m (X.put w v))) :
    d ≤ cond W X.read (m &ₘ y) := by
  let Q := pred W X.read (m &ₘ y)
  let g := fun w => -log (Q (m w,y w) (X.read w))
  rw [cond_expand]
  change _ ≤ ∑ w, W.p w * g w
  rw [← X.average g,← one_mul d,← W.total,sum_mul]
  apply sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (W.pos w).le
  let q := fun u => Q (u,y w)
  have pos (v : E) : 0 < q (m (X.put w v)) (id v) := by
    simpa only [q,Q,id_eq,pair,fix,X.read_put] using pred_pos W X.read (m &ₘ y) (X.put w v)
  apply (h w).trans
  have u := score_bound P id (fun v => m (X.put w v)) q
    (fun _ => pred_nn _ _ _ _) (fun _ => pred_sum _ _ _ _) pos
  simpa only [g,q,id_eq,fix,X.read_put] using u

theorem step_loss (a : Ω → A) (b : Ω → B) (p : Ω → D)
    (h : ∀ x z, y x = y z → p x = p z) :
    cond W a y ≤ cond W a (b &ₘ p) + cond W b y := by
  have l := output_le W a (a &ₘ b) y (fun _ _ e => congrArg Prod.fst e)
  rw [chain,add_comm] at l
  exact l.trans (add_le_add (cond_refine W a (b &ₘ p) (b &ₘ y) (fun x z e =>
    Prod.ext (congrArg (Prod.fst : B × Y → B) e)
      (h x z (congrArg (Prod.snd : B × Y → Y) e)))) le_rfl)

def early (W : Source Ω) (s : ℕ → Ω → A) (p : ℕ → Ω → D) (T : ℕ) :=
  ∑ t ∈ range T, cond W (s t) (s (t+1) &ₘ p t)

def through (W : Source Ω) (s : ℕ → Ω → A) (p : ℕ → Ω → D) (T : ℕ) (m : Ω → M) :=
  early W s p T + cond W (s T) (m &ₘ p T)

theorem telescope (s : ℕ → Ω → A) (p : ℕ → Ω → D) (T : ℕ)
    (ports : ∀ t, ∀ x z, y x = y z → p t x = p t z) :
    cond W (s 0) y ≤ early W s p T + cond W (s T) y := by
  induction T with
  | zero => simp [early]
  | succ t ih =>
    rw [early,sum_range_succ,add_assoc]
    exact ih.trans (add_le_add le_rfl (step_loss _ _ _ _ (ports t)))

theorem last_lower (s : ℕ → Ω → A) (p : ℕ → Ω → D) (T : ℕ) (m : Ω → M)
    (ports : ∀ t, ∀ x z, y x = y z → p t x = p t z)
    (read : ∀ x z, s 0 x = s 0 z → y x = y z → X.read x = X.read z)
    (fix : ∀ w v, y (X.put w v) = y w)
    (d : ℝ) (h : ∀ w, d ≤ cond P id (fun v => m (X.put w v)))
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    z * H P id + (1-z)*d ≤ through W s p T m + z * H W m := by
  have before {Z : Type} [Fintype Z] [DecidableEq Z] (b : Ω → Z) (hy : ∀ x z, b x = b z → y x = y z) :
      cond W X.read b ≤ through W s p T m + cond W m b := by
    have a := output_le W X.read (s 0 &ₘ b) b
      (fun x z e => read x z (congrArg Prod.fst e) (hy _ _ (congrArg Prod.snd e)))
    rw [chain,cond_of_function W b b (fun _ _ h => h),zero_add,
      cond_equiv (W:=W) (s 0) (b &ₘ b) b (by simp [pair])] at a
    have u (t) (x z) (e : b x = b z) := ports t x z (hy x z e)
    have l := telescope (W:=W) b s p T u
    have v := step_loss (W:=W) b (s T) m (p T) (u T)
    unfold through
    linarith only [a,l,v]
  have bd := before (m &ₘ y) (fun _ _ e => congrArg Prod.snd e)
  rw [cond_of_function W m _ (fun _ _ e => congrArg Prod.fst e),add_zero] at bd
  have l := (fresh_bound X y m fix d h).trans bd
  have a := before y (fun _ _ e => e)
  have eq : cond W X.read y = H P id := by
    have u := factor_entropy X y id fix
    change H W (X.read &ₘ y) = _ at u
    rw [cond,u,add_sub_cancel_right]
  rw [eq] at a
  have v := a.trans (add_le_add le_rfl (cond_le W m y))
  linarith only [mul_le_mul_of_nonneg_left v hz,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hz')]

#print axioms last_lower
end DelayedInformation.Blocks

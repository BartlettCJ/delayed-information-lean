import GraphBound

/-! A resampled independent coordinate. The outside data may have any
alphabet. The constant will not depend on that alphabet or the message. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

structure Coordinate {Ω S : Type} [Fintype Ω] [Fintype S]
    (W : Source Ω) (P : Source S) where
  read : Ω → S
  put : Ω → S → Ω
  read_put : ∀ w v, read (put w v) = v
  average : ∀ g : Ω → ℝ, (∑ w, W.p w * ∑ v, P.p v * g (put w v)) = ∑ w, W.p w * g w

variable {Ω S M D A B C : Type} [Fintype Ω] [Fintype S] [Nonempty S] [DecidableEq S]
variable [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D]
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
variable {W : Source Ω} {P : Source S} (X : Coordinate W P) (m : Ω → M) (d : Ω → D)

def finer (a : S → A) := (a ∘ X.read) &ₘ d
def full := X.read &ₘ d

omit [Nonempty S] [Fintype A] [Fintype M] [Fintype D] in
theorem coarse_pos (a : S → A) (w : Ω) (v : S) (u : M)
    (hp : 0 < pred W m (full X d) (v,d w) u) :
    0 < pred W m (finer X d a) (a v,d w) u := by
  have h : (cell (m &ₘ full X d) (u,(v,d w))).Nonempty := by
    by_contra e
    simp [pred,mass,not_nonempty_iff_eq_empty.mp e] at hp
  obtain ⟨z,hz⟩ := h
  simp only [mem_cell,pair,full,Prod.mk.injEq] at hz
  have t := pred_pos W m (finer X d a) z
  simpa only [finer,pair,Function.comp_apply,hz.1,hz.2.1,hz.2.2] using t

omit [Nonempty S] in
theorem excess (a : S → A) :
    cond W m (finer X d a) - cond W m (full X d) =
      ∑ w, W.p w * ∑ u, kl (pred W m (full X d) (X.read w,d w) u)
        (pred W m (finer X d a) (a (X.read w),d w) u) := by
  rw [← bayes_risk W m (finer X d a),regret]
  · rfl
  · intro x z h
    simp only [full,pair,Prod.mk.injEq] at h
    simp only [finer,pair,Function.comp_apply,h.1,h.2]

def GraphControl (P : Source S) (a : S → A) (b : S → B) (c : S → C) (K : ℝ) :=
  ∀ (q r t : S → ℝ),
    (∀ x, 0 ≤ q x) → (∀ x, 0 ≤ r x) → (∀ x, 0 ≤ t x) →
    (∀ x, 0 < q x → 0 < r x) → (∀ x, 0 < q x → 0 < t x) →
    (∀ x z, a x = a z → r x = r z) → (∀ x z, b x = b z → t x = t z) →
    ∀ x z, c x = c z → q x ≤ q z → kl (q x) (q z) ≤ K * charge P q r t

theorem local_bound (a : S → A) (b : S → B) (c : S → C) {K : ℝ}
    (control : GraphControl P a b c K) (fix : ∀ w v, d (X.put w v) = d w) :
    cond W m (finer X d c) - cond W m (full X d) ≤ K *
      ((cond W m (finer X d a) - cond W m (full X d)) +
       (cond W m (finer X d b) - cond W m (full X d))) := by
  classical
  let Q := fun (z : D) u (v : S) => pred W m (full X d) (v,z) u
  let R := fun (z : D) u (v : S) => pred W m (finer X d a) (a v,z) u
  let T := fun (z : D) u (v : S) => pred W m (finer X d b) (b v,z) u
  have pick (z : D) (u : M) (l : C) :
      ∃ v, ∀ x, c x = l → c v = l ∧ Q z u x ≤ Q z u v := by
    by_cases h : (cell c l).Nonempty
    · obtain ⟨v,hv,e⟩ := exists_max_image (cell c l) (Q z u) h
      exact ⟨v,fun x hx => ⟨mem_cell.mp hv,e x (mem_cell.mpr hx)⟩⟩
    · exact ⟨Classical.arbitrary _,fun x hx => (h ⟨x,mem_cell.mpr hx⟩).elim⟩
  choose top ht using pick
  let r := fun w u => Q (d w) u (top (d w) u (c (X.read w)))
  have le := predictor_upper W m (finer X d c) r (by
    intro x z e
    simp only [finer,pair,Function.comp_apply,Prod.mk.injEq] at e
    simp only [r,e.1,e.2]) (fun _ _ => pred_nn _ _ _ _ _) (by
      intro w
      exact (pred_pos W m (full X d) w).trans_le (ht (d w) (m w) _ (X.read w) rfl).2)
  apply le_trans (sub_le_sub le le_rfl)
  rw [regret W m (full X d) r (by
    intro x z e
    simp only [full,pair,Prod.mk.injEq] at e
    simp only [r,e.1,e.2]), excess X m d a, excess X m d b]
  let cost := fun w v u => kl (Q (d w) u v) (R (d w) u v) + kl (Q (d w) u v) (T (d w) u v)
  have one (w : Ω) (u : M) :
      kl (Q (d w) u (X.read w)) (r w u) ≤ K * ∑ v, P.p v * cost w v u := by
    have h := ht (d w) u _ (X.read w) rfl
    exact control (Q (d w) u) (R (d w) u) (T (d w) u)
      (fun _ => pred_nn _ _ _ _ _) (fun _ => pred_nn _ _ _ _ _) (fun _ => pred_nn _ _ _ _ _)
      (fun v => coarse_pos X m d a w v u) (fun v => coarse_pos X m d b w v u)
      (fun x z e => by simp only [R,e]) (fun x z e => by simp only [T,e])
      _ _ h.1.symm h.2
  let g := fun w => ∑ u, cost w (X.read w) u
  have e (w : Ω) : (∑ v, P.p v * g (X.put w v)) = ∑ u, ∑ v, P.p v * cost w v u := by
    simp only [g,cost,X.read_put,fix,mul_sum]
    rw [sum_comm]
  have h : (∑ w, W.p w * ∑ u, kl (Q (d w) u (X.read w)) (r w u)) ≤
      K * ∑ w, W.p w * g w := by
    rw [← X.average g,mul_sum]
    apply sum_le_sum
    intro w _
    rw [e,mul_left_comm K]
    apply mul_le_mul_of_nonneg_left _ (W.pos w).le
    rw [mul_sum]
    exact sum_le_sum (fun u _ => one w u)
  simpa only [g,cost,Q,R,T,sum_add_distrib,mul_add,full,pair] using h

#print axioms local_bound
end DelayedInformation.Blocks

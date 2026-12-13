import Position
import Sharing

/-! A block encoder gives a point of the convex hull at its entropy rate. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

theorem hull_add {A : Set Point} {p q : Point} (hp : p ∈ convexHull ℝ A)
    (hq : q ∈ A) (n : ℕ) :
    ∃ w ∈ convexHull ℝ A, (n+1:ℝ)*w.1 = n*p.1 + q.1 ∧ (n+1:ℝ)*w.2 = n*p.2 + q.2 := by
  let a := (n:ℝ) / (n+1)
  let b := 1 / (n+1:ℝ)
  have h : a+b = 1 := by unfold a b; rw [← add_div,div_self (by positivity)]
  have m := convex_convexHull ℝ A hp (subset_convexHull ℝ A hq)
    (show 0 ≤ a by unfold a; positivity) (show 0 ≤ b by unfold b; positivity) h
  have u (x y : ℝ) : (n+1:ℝ)*(a*x+b*y) = n*x+y := by
    unfold a b
    rw [mul_add,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (by positivity),
        mul_div_cancel₀ _ (by positivity),one_mul]
  exact ⟨_,m,u _ _,u _ _⟩

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
variable {X M : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
variable (P : ∀ i, Source (X i)) (f : (∀ i, X i) → Y) (R : Access X)

omit [∀ i, DecidableEq (X i)] in
theorem allowed_zero : (0,0) ∈ allowed P f R := by
  let K : Family X (fun _ => Unit) := fun i => code (fun _ => ())
  have e : together K = code (fun _ => fun _ => ()) := by
    funext x u
    simp [together,K,code,funext_iff]
  exact ⟨_,inferInstance,K,fun _ => code_ok _,fun _ _ _ _ => rfl,by rw [e,code_zero]⟩

omit [∀ i, DecidableEq (X i)] in
theorem allowed_sides : ∀ p ∈ allowed P f R, sides (H (independent P) f) p := by
  rintro _ ⟨_,_,K,hk,_,rfl⟩
  exact ⟨(dataProcessing _ _ _ (joint_kernel K hk)).1,(saturation _ _ _ (joint_kernel K hk)).1⟩

variable {n : ℕ} (m : ∀ i, Block n (X i) → M i)

theorem hull_encoder (refl : ∀ i x, R i x x) (read : observes R m) :
    let W := independent (blocks P n)
    ∃ p ∈ convexHull ℝ (allowed P f R),
      n * p.1 = H W (collect m) ∧
      H W (observe n f) - cond W (observe n f) (collect m) ≤ n*p.2 := by
  let W := independent (blocks P n)
  let d := fun s => cond W (collect m) (seen (letters n) s id)
  let e := fun s => cond W (collect m) (seen (letters n) s f)
  have step (s : Finset (Fin n)) : ∃ p ∈ convexHull ℝ (allowed P f R),
      s.card * p.1 = d ∅ - d s ∧ e ∅ - e s ≤ s.card * p.2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,subset_convexHull ℝ _ (allowed_zero P f R),by simp⟩
    | @insert k s hk ih =>
      obtain ⟨w,hw,a,b⟩ := ih
      obtain ⟨u,hu,c,l⟩ := hull_add hw (position_point P f R m refl read s k hk) s.card
      have h := position_bounds P f m s k hk
      rw [card_insert_of_not_mem hk,Nat.cast_add,Nat.cast_one]
      refine ⟨u,hu,?_,?_⟩
      · rw [c,← h.1,a]
        unfold d W
        ring
      · rw [l]
        apply le_trans _ (add_le_add b h.2)
        unfold e W
        exact le_of_eq (by ring)
  have first {A : Type} [Fintype A] [DecidableEq A] (a : (∀ i, X i) → A) :
      cond W (collect m) (seen (letters n) ∅ a) = H W (collect m) := by
    rw [← cond_const W (collect m) ()]
    apply cond_equiv
    simp [seen_eq]
  have full : d univ = 0 := by
    apply cond_of_function
    intro x z h
    rw [seen_eq] at h
    exact congrArg (collect m) (inj_time P n x z (fun k => h k (mem_univ k)))
  have last : e univ = cond W (collect m) (observe n f) := by
    apply cond_equiv
    simp [seen,letters,observe,funext_iff]
  obtain ⟨p,hp,a,b⟩ := step univ
  rw [full,sub_zero,card_univ,Fintype.card_fin] at a
  rw [last,card_univ,Fintype.card_fin] at b
  unfold d at a
  unfold e at b
  rw [first] at a b
  refine ⟨p,hp,a,?_⟩
  rw [mutual_symm]
  exact b

theorem entropy_converse (refl : ∀ i x, R i x x) (read : observes R m)
    (hn : 1 ≤ n) {r : ℝ} (h : H (independent (blocks P n)) (collect m) ≤ n*r) :
    H (independent (blocks P n)) (observe n f) -
      cond (independent (blocks P n)) (observe n f) (collect m) ≤
        n * best (allowed P f R) r := by
  obtain ⟨p,hp,a,b⟩ := hull_encoder P f R m refl read
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have le : p.1 ≤ r := (mul_le_mul_iff_of_pos_left pos).mp (a.le.trans h)
  exact b.trans (mul_le_mul_of_nonneg_left (lower_best (allowed_sides P f R) le hp) pos.le)

#print axioms entropy_converse
end DelayedInformation.Blocks

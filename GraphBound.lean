import Divergence

/-! Control variation along paths in a finite support graph, then
bound the regret of the componentwise maximum by the two local regrets. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {S A B C : Type}

def edges (a : S → A) (b : S → B) (x z : S) := a x = a z ∨ b x = b z

lemma twice (x y z : ℝ) : (x-z)^2 ≤ 2 * ((x-y)^2 + (z-y)^2) := by
  nlinarith [sq_nonneg (x+z-2*y)]

def controls (R : S → S → Prop) (x z : S) (d : ℝ) :=
  ∀ (q : S → ℝ) (e : ℝ), 0 ≤ e →
    (∀ u v, R u v → (q u-q v)^2 ≤ e) → (q x-q z)^2 ≤ d * e

theorem path (R : S → S → Prop) {x z : S} (h : Relation.EqvGen R x z) :
    ∃ d : ℝ, 0 < d ∧ controls R x z d := by
  induction h with
  | rel x z e => exact ⟨1,one_pos,fun _ _ _ he => by simpa using he x z e⟩
  | refl => exact ⟨1,one_pos,fun _ _ ht _ => by simpa using ht⟩
  | symm x z _ ih =>
    obtain ⟨d,pos,u⟩ := ih
    exact ⟨d,pos,fun q e he r => by rw [sub_sq_comm]; exact u q e he r⟩
  | trans x y z _ _ i j =>
    obtain ⟨d,p,u⟩ := i
    obtain ⟨d',p',w⟩ := j
    refine ⟨2*(d+d'),by positivity,fun q e he r => ?_⟩
    have v := w q e he r
    rw [sub_sq_comm] at v
    linarith only [twice (q x) (q y) (q z),v,u q e he r]

variable [Fintype S] [Nonempty S]
theorem paths (R : S → S → Prop) :
    ∃ d : ℝ, 0 < d ∧ ∀ x z, Relation.EqvGen R x z → controls R x z d := by
  classical
  have one (p : S × S) :
      ∃ d : ℝ, 0 < d ∧ (Relation.EqvGen R p.1 p.2 → controls R p.1 p.2 d) := by
    by_cases h : Relation.EqvGen R p.1 p.2
    · obtain ⟨d,hp,hc⟩ := path R h
      exact ⟨d,hp,fun _ => hc⟩
    · exact ⟨1,one_pos,fun he => (h he).elim⟩
  choose d pos ctrl using one
  obtain ⟨p,_,maxp⟩ := exists_max_image univ d univ_nonempty
  exact ⟨d p,pos p,fun x z h q e he r =>
    (ctrl (x,z) h q e he r).trans (mul_le_mul_of_nonneg_right (maxp (x,z) (mem_univ _)) he)⟩

variable (P : Source S) (a : S → A) (b : S → B) (c : S → C)

def charge (q r t : S → ℝ) :=
  ∑ x, P.p x * (kl (q x) (r x) + kl (q x) (t x))

theorem graph_bound (connect : ∀ x z, c x = c z → Relation.EqvGen (edges a b) x z) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q r t : S → ℝ),
      (∀ x, 0 ≤ q x) →
      (∀ x, 0 ≤ r x) → (∀ x, 0 ≤ t x) →
      (∀ x, 0 < q x → 0 < r x) → (∀ x, 0 < q x → 0 < t x) →
      (∀ x z, a x = a z → r x = r z) → (∀ x z, b x = b z → t x = t z) →
      ∀ x z, c x = c z → q x ≤ q z → kl (q x) (q z) ≤ K * charge P q r t := by
  classical
  obtain ⟨d,pd,hd⟩ := paths (edges a b)
  obtain ⟨v,_,hv⟩ := exists_min_image univ P.p univ_nonempty
  have pv := P.pos v
  refine ⟨4*d*(4/(P.p v)),by positivity,?_⟩
  intro q r t hq hr ht qr qt ar bt
  let E := charge P q r t
  have l (x) := root_lower (hq x) (hr x) (qr x)
  have u (x) := root_lower (hq x) (ht x) (qt x)
  have A (x) := (sq_nonneg _).trans (l x)
  have B' (x) := (sq_nonneg _).trans (u x)
  have nn (x) := mul_nonneg (P.pos x).le (add_nonneg (A x) (B' x))
  have ne : 0 ≤ E := sum_nonneg fun x _ => nn x
  have sum (x) : kl (q x) (r x) + kl (q x) (t x) ≤ E/P.p v := by
    rw [le_div_iff₀ pv,mul_comm]
    exact (mul_le_mul_of_nonneg_right (hv x (mem_univ _)) (add_nonneg (A x) (B' x))).trans
      (single_le_sum (fun j _ => nn j) (mem_univ x))
  have edge (x z) (h : edges a b x z) : (√(q x)-√(q z))^2 ≤ 4*(E/P.p v) := by
    rcases h with h|h
    · have e := twice (√(q x)) (√(r x)) (√(q z))
      have eq := ar x z h
      have ee : (√(q z) - √(r x))^2 ≤ kl (q z) (r z) := by rw [eq]; exact l z
      linarith only [e,ee,l x,sum x,sum z,B' x,B' z]
    · have e := twice (√(q x)) (√(t x)) (√(q z))
      have eq := bt x z h
      have ee : (√(q z) - √(t x))^2 ≤ kl (q z) (t z) := by rw [eq]; exact u z
      linarith only [e,ee,u x,sum x,sum z,A x,A z]
  intro x z h hle
  have bound := hd x z (connect x z h) (fun j => √(q j)) (4*(E/P.p v)) (by positivity) edge
  refine (root_upper (hq x) hle).trans ((mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
  change 4 * (d * (4 * (E / P.p v))) ≤ 4*d*(4/P.p v)*E
  exact le_of_eq (by ring)

#print axioms graph_bound
end DelayedInformation.Blocks

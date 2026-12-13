import LocalCode

/-! Exact scaling of the rate, density dispersion and relevance of
a memoryless channel. Zero transition probabilities are allowed. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {X U D Y : Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
  [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
variable (P : Source X) (K : X → U → ℝ) (n : ℕ)

def repeatK := together (fun _ : Fin n => K)
omit [DecidableEq X] [DecidableEq U] [Fintype X] in
theorem repeat_stoch (hk : Stoch K) : Stoch (repeatK K n) :=
  joint_kernel (fun _ : Fin n => K) (fun _ => hk)

omit [DecidableEq X] [DecidableEq U] in
theorem repeat_rate (hk : Stoch K) : rate (iid P n) (repeatK K n) = n * rate P K := by
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    rate_product (fun _ : Fin n => P) (fun _ => K) (fun _ => hk)

omit [DecidableEq X] [Fintype X] [DecidableEq D] [Fintype U] in
theorem repeat_law (W : Source D) (f : X → D → U) (law : ∀ x, mass W (f x) = K x)
    (x : Block n X) :
    mass (iid W n) (collect (fun j => f (x j))) = repeatK K n x := by
  funext u
  unfold iid
  rw [drawn_mass (fun _ : Fin n => W) (fun _ => f) x]
  exact prod_congr rfl fun j _ => congrFun (law (x j)) (u j)

omit [DecidableEq X] [DecidableEq D] [DecidableEq U] in
theorem cross_walk (W : Source D) (g : X × D → ℝ) (hz : avg (cross P W) g = 0) :
    avg (cross (iid P n) (iid W n))
      (fun z => (∑ k, g (z.1 k,z.2 k)) ^ 2) = n * second (cross P W) g := by
  let e : (Block n X × Block n D) ≃ Block n (X × D) :=
    ⟨fun z i => (z.1 i,z.2 i),fun z => (fun i => (z i).1,fun i => (z i).2),
      fun _ => rfl,fun _ => rfl⟩
  have h := (walk_moments (cross P W) g hz (univ : Finset (Fin n))).2.1
  rw [card_univ,Fintype.card_fin] at h
  refine Eq.trans ?_ h
  apply Fintype.sum_equiv e
  intro z
  simp only [e,Equiv.coe_fn_mk,walk,cross,iid,independent,prod_mul_distrib]

theorem repeat_spread (hk : Stoch K) :
    spread (iid P n) (repeatK K n) = √(n:ℝ) * spread P K := by
  obtain ⟨D,fin,de,W,f,_,t⟩ := lemma2 P K hk
  let g := fun z : X × D => density P K z.1 (simulated f z) - rate P K
  have hz : avg (cross P W) g = 0 := by
    unfold g
    rw [avg_sub,avg_const,simulated_avg P W K f t.law (density P K),density_mean,sub_self]
  let b := fun x : Block n X => collect (fun j => f (x j))
  have eq (z : Block n X × Block n D) :
      density (iid P n) (repeatK K n) z.1 (simulated b z) - rate (iid P n) (repeatK K n) =
      ∑ k, g (z.1 k,z.2 k) := by
    have pos (j : Fin n) : 0 < K (z.1 j) (f (z.1 j) (z.2 j)) := by
      rw [← t.law (z.1 j)]
      exact mass_here _ _ _
    rw [repeat_rate P K n hk,density]
    have w : out (iid P n) (repeatK K n) (simulated b z) =
        ∏ j, out P K (f (z.1 j) (z.2 j)) := output_product (fun _ : Fin n => P) (fun _ => K) _
    rw [w]
    change log (∏ j, K (z.1 j) (f (z.1 j) (z.2 j))) - _ - _ = _
    rw [Real.log_prod _ _ (fun j _ => (pos j).ne'),
      Real.log_prod _ _ (fun j _ => (out_pos P K hk _ _ (pos j)).ne')]
    simp only [g,density,simulated,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold spread
  rw [← simulated_avg (iid P n) (iid W n) (repeatK K n) b (repeat_law K n W f t.law)
    (fun x u => (density (iid P n) (repeatK K n) x u - rate (iid P n) (repeatK K n))^2)]
  simp_rw [eq]
  rw [cross_walk P n W g hz,Real.sqrt_mul (Nat.cast_nonneg n)]
  unfold second g
  rw [simulated_avg P W K f t.law (fun x u => (density P K x u - rate P K)^2)]

set_option maxHeartbeats 650000 in
theorem repeat_value (hk : Stoch K) (y : X → Y) :
    value (iid P n) (repeatMap y n) (repeatK K n) = n * value P y K := by
  obtain ⟨D,fin,de,W,f,_,t⟩ := lemma2 P K hk
  let b := fun x : Block n X => collect (fun j => f (x j))
  let Z := cross (iid P n) (iid W n)
  have e : H Z (firstY (repeatMap y n) &ₘ simulated b) =
      H Z (fun z j => (y (z.1 j),f (z.1 j) (z.2 j))) := by
    apply sameH
    intro z w
    simp only [firstY,repeatMap,simulated,b,collect,pair,Prod.mk.injEq,funext_iff,forall_and]
  have add (g : X × D → Y × U) :
      H Z (fun z j => g (z.1 j,z.2 j)) = n*H (cross P W) g := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      cross_collect (fun _ : Fin n => P) (fun _ => W) (fun _ => g)
  have sec : H Z (simulated b) = n * H (cross P W) (simulated f) := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      cross_collect (fun _ : Fin n => P) (fun _ => W) (fun _ => simulated f)
  have fst : H Z (firstY (repeatMap y n) &ₘ simulated b) =
      n * H (cross P W) (firstY y &ₘ simulated f) := e.trans (add (firstY y &ₘ simulated f))
  rw [value,value,repeat_entropy,← simulated_cond P W K f t.law,
      ← simulated_cond (iid P n) (iid W n) (repeatK K n) b (repeat_law K n W f t.law),
      cond,cond,fst,sec]
  ring

#print axioms repeat_value
#print axioms repeat_spread
end DelayedInformation.Blocks

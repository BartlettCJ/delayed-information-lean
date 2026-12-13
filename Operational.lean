import Linear

/-! Attainment and the two-event cost identity in Section 6. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem finite_alloc (B : ℕ) : Finite (Allocation ι B) := by
  have le (d : Allocation ι B) (i : ι) : d.size i ≤ B := by
    apply le_trans _ d.fits
    rw [← mul_prod_erase _ _ (mem_univ i)]
    exact Nat.le_mul_of_pos_right _ (prod_pos fun _ _ => d.pos _)
  let emb := fun (d : Allocation ι B) (i : ι) =>
    (⟨d.size i,Nat.lt_succ_of_le (le d i)⟩ : Fin (B+1))
  apply Finite.of_injective emb
  intro d e h
  have eq : d.size = e.size := funext fun i => congrArg Fin.val (congrFun h i)
  cases d
  cases e
  congr

variable {Ω Y M : Type} [Fintype Ω] [DecidableEq Ω] [Fintype Y] [DecidableEq Y]
    [Fintype M] [DecidableEq M]

def twoCost (P : Source Ω) (f : Ω → Y) (m : Ω → M) :=
  cond P id m + cond P m f

theorem cost_eq (P : Source Ω) (f : Ω → Y) (m : Ω → M) :
    twoCost P f m = H P id - (H P f - cond P f m) := by
  have h := mutual_symm P id m
  rw [cond_of_function P m id (fun _ _ e => congrArg m e)] at h
  rw [twoCost,mutual_symm P f m]
  linarith

variable {X : ι → Type} [∀ i, Fintype (X i)] (P : ∀ i, Source (X i))
variable (f : (∀ i, X i) → Y)

theorem best_separate (B : ℕ) (hb : 1 ≤ B) :
    IsGreatest (gains P f B) (relevance P f B) := by
  classical
  letI : Finite (Allocation ι B) := finite_alloc _
  let D := Σ d : Allocation ι B, ∀ i, X i → Msg d i
  let val := fun m : D => H (independent P) f - cond (independent P) f (collect m.2)
  have fin : (gains P f B).Finite := by
    apply (Set.finite_range val).subset
    rintro _ ⟨d,m,rfl⟩
    exact ⟨⟨d,m⟩,rfl⟩
  obtain ⟨w,hw⟩ := gains_ne P f hb
  have ne : fin.toFinset.Nonempty := ⟨w,fin.mem_toFinset.mpr hw⟩
  have hz : IsGreatest (gains P f B) (fin.toFinset.max' ne) :=
    ⟨fin.mem_toFinset.mp (max'_mem _ ne),fun x h => le_max' _ x (fin.mem_toFinset.mpr h)⟩
  unfold relevance
  rw [hz.csSup_eq]
  exact hz

theorem same_joint (n B : ℕ) :
    joint (independent (blocks P n)) (observe n f) B = J P f n B := by
  have eq : (fun g : Block n Y → Fin B => H (independent (blocks P n)) (g ∘ observe n f)) =
      (fun g : Block n Y → Fin B => H (iid (independent P) n) (g ∘ repeatMap f n)) :=
    funext (same_output P f n)
  unfold J joint loss
  rw [eq,output_entropy,repeat_entropy]

variable [∀ i, DecidableEq (X i)]

def jointCosts (n B : ℕ) := Set.range (fun m : ArrayX n X → Fin B =>
  twoCost (independent (blocks P n)) (observe n f) m)
def separateCosts (n B : ℕ) : Set ℝ :=
  {z | ∃ (d : Allocation ι B) (m : ∀ i, Block n (X i) → Msg d i),
    twoCost (independent (blocks P n)) (observe n f) (collect m) = z}

theorem two_event (n B : ℕ) (hb : 1 ≤ B) :
    let h := H (independent (blocks P n)) id
    IsLeast (jointCosts P f n B) (h - J P f n B) ∧
    IsLeast (separateCosts P f n B) (h - V P f n B) := by
  have j := joint_opt (independent (blocks P n)) (observe n f) hb
  rw [same_joint] at j
  have s := best_separate (blocks P n) (observe n f) _ hb
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · obtain ⟨m,e⟩ := j.1
    exact ⟨m,(cost_eq _ _ _).trans (congrArg (fun w => H (independent (blocks P n)) id - w) e)⟩
  · rintro _ ⟨m,rfl⟩
    exact le_trans (sub_le_sub_left (j.2 (Set.mem_range_self m)) _) (cost_eq _ _ m).symm.le
  · obtain ⟨d,m,e⟩ := s.1
    exact ⟨d,m,(cost_eq _ _ _).trans (congrArg (fun w => H (independent (blocks P n)) id - w) e)⟩
  · rintro _ ⟨d,m,rfl⟩
    exact le_trans (sub_le_sub_left (s.2 ⟨d,m,rfl⟩) _) (cost_eq _ _ (collect m)).symm.le

theorem saving_is_cost_gap (n : ℕ) (r : ℝ) :
    let B := states (n*r)
    ∃ a b : ℝ, IsLeast (jointCosts P f n B) a ∧ IsLeast (separateCosts P f n B) b ∧
      b-a = saving P f r n := by
  obtain ⟨j,s⟩ := two_event P f n _ (states_pos (n*r))
  exact ⟨_,_,j,s,by unfold saving; ring⟩

#print axioms finite_alloc
#print axioms saving_is_cost_gap
end DelayedInformation.Blocks

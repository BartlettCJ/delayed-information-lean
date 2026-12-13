import TerminalPath

/-! Optimisation of the last summary. A separate last state is required
to factor locally, while all preceding updates may be joint. -/
noncomputable section
open Finset
namespace DelayedInformation.Blocks

variable {Ω E Y A D : Type} [Fintype Ω] [Fintype E] [DecidableEq E]
variable [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
variable [Fintype D] [DecidableEq D] {W : Source Ω} {P : Source E}
variable {s : ℕ → Ω → A} {p : ℕ → Ω → D} {T : ℕ} {y : Ω → Y}
variable {z : ℝ} {B : ℕ}

def terminalCosts (W : Source Ω) (a : Ω → A) (p : ℕ → Ω → D)
    (T B : ℕ) (z : ℝ) : Set ℝ :=
  {c | ∃ (r : ℕ → Ω → A) (m : Ω → Fin B), r 0 = a ∧ causal r p T m ∧
    through W r p T m + z * H W m = c}

theorem joint_terminal (X : Coordinate W P) (h : Route X y p T s)
    (hb : 1 ≤ B) (hz : 0 ≤ z) (hu : z ≤ 1) :
    IsLeast (terminalCosts W (s 0) p T B z) (z*H P id + (1-z)*loss P id (Fin B)) := by
  letI : Nonempty (Fin B) := ⟨⟨0,hb⟩⟩
  have low : z*H P id + (1-z)*loss P id (Fin B) ∈ lowerBounds (terminalCosts W (s 0) p T B z) := by
    rintro _ ⟨r,m,eq,_,rfl⟩
    apply last_lower X y r p T m h.ports _ h.fix _ (fun _ => loss_le _ _ _) hz hu
    rw [eq]
    exact h.read
  obtain ⟨g,e⟩ := loss_attained P id (Fin B)
  rw [Function.comp_id] at e
  have u := last_upper X h g z
  rw [← e] at u
  have mem : through W s p T (g ∘ X.read) + z * H W (g ∘ X.read) ∈
      terminalCosts W (s 0) p T B z := ⟨s,_,rfl,encodes X h g,rfl⟩
  exact ⟨(le_antisymm u (low mem)) ▸ mem,low⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (Q : ∀ i, Source (S i))

theorem aggregate_attained (hb : 1 ≤ B) :
    ∃ d : Allocation ι B, aggregate Q (fun _ => id) B = sumLoss Q (fun _ => id) d := by
  classical
  letI : Finite (Allocation ι B) := finite_alloc _
  letI : Fintype (Allocation ι B) := Fintype.ofFinite _
  letI : Nonempty (Allocation ι B) := ⟨emptyAlloc ι hb⟩
  obtain ⟨d,_,h⟩ := exists_min_image (univ : Finset (Allocation ι B))
    (sumLoss Q (fun _ => id)) univ_nonempty
  exact ⟨d,le_antisymm (aggregate_le _ _ _) (le_aggregate _ _ hb _ (fun v => h v (mem_univ _)))⟩

def factorCosts (W : Source Ω) (a : Ω → A) (p : ℕ → Ω → D)
    (T B : ℕ) (z : ℝ) (ok : ∀ d : Allocation ι B, (Ω → ∀ i, Msg d i) → Prop) : Set ℝ :=
  {c | ∃ (r : ℕ → Ω → A) (d : Allocation ι B) (m : Ω → ∀ i, Msg d i),
    r 0 = a ∧ causal r p T m ∧ ok d m ∧ through W r p T m + z * H W m = c}

theorem factor_terminal (X : Coordinate W (independent Q)) (h : Route X y p T s)
    (hb : 1 ≤ B) (hz : 0 ≤ z) (hu : z ≤ 1)
    (ok : ∀ d : Allocation ι B, (Ω → ∀ i, Msg d i) → Prop)
    (allow : ∀ d (g : ∀ i, S i → Msg d i), ok d (collect g ∘ X.read))
    (fixed : ∀ d m, ok d m → ∀ w, ∃ g : ∀ i, S i → Msg d i,
      (fun v => m (X.put w v)) = collect g) :
    IsLeast (factorCosts W (s 0) p T B z ok)
      (z*H (independent Q) id + (1-z)*aggregate Q (fun _ => id) B) := by
  have low : z*H (independent Q) id + (1-z)*aggregate Q (fun _ => id) B ∈
      lowerBounds (factorCosts W (s 0) p T B z ok) := by
    rintro _ ⟨r,d,m,eq,_,hm,rfl⟩
    apply last_lower X y r p T m h.ports _ h.fix _ _ hz hu
    · rw [eq]
      exact h.read
    intro w
    obtain ⟨g,e⟩ := fixed d m hm w
    rw [e]
    apply (aggregate_le _ _ d).trans
    have a := mutual_symm (independent Q) id (collect g)
    rw [cond_of_function _ (collect g) id (fun _ _ e => congrArg (collect g) e),sub_zero] at a
    rw [show cond (independent Q) id (collect g) = H (independent Q) id - H (independent Q) (collect g) by linarith only [a]]
    have eq : id = collect (fun i => (id : S i → S i)) := rfl
    rw [eq,collect_H,collect_H,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    exact loss_map (Q i) id (g i)
  obtain ⟨d,e⟩ := aggregate_attained Q hb
  obtain ⟨g,hg⟩ := best_labels Q (fun _ => id) d
  have r : aggregate Q (fun _ => id) B = H (independent Q) id - H (independent Q) (collect g) :=
    e.trans hg
  have u := last_upper X h (collect g) z
  rw [← r] at u
  have mem : through W s p T (collect g ∘ X.read) + z * H W (collect g ∘ X.read) ∈
      factorCosts W (s 0) p T B z ok :=
    ⟨s,d,_,rfl,encodes X h _,allow d g,rfl⟩
  exact ⟨(le_antisymm u (low mem)) ▸ mem,low⟩

#print axioms joint_terminal
#print axioms factor_terminal
end DelayedInformation.Blocks

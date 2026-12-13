import CriticalSplit
import Translations

/-! The terminal minimum with integer bit registers. -/
noncomputable section
open Finset
namespace DelayedInformation.Blocks

variable {Ω E Y A D : Type} [Fintype Ω] [Fintype E] [DecidableEq E]
variable [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
variable [Fintype D] [DecidableEq D] {W : Source Ω} {P : Source E}
variable {s : ℕ → Ω → A} {p : ℕ → Ω → D} {T : ℕ} {y : Ω → Y}
variable {z : ℝ} {B : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (Q : ∀ i, Source (S i))


def binarySizes (d : Allocation ι B) := ∀ i, ∃ k : ℕ, d.size i = 2^k

theorem bits_attained (hb : 1 ≤ B) :
    ∃ d₀ : Allocation ι B, binarySizes d₀ ∧ ∀ d : Allocation ι B, binarySizes d →
      sumLoss Q (fun _ => id) d₀ ≤ sumLoss Q (fun _ => id) d := by
  classical
  letI : Finite (Allocation ι B) := finite_alloc _
  letI : Fintype (Allocation ι B) := Fintype.ofFinite _
  let s := univ.filter (fun d : Allocation ι B => binarySizes d)
  have ne : s.Nonempty := ⟨emptyAlloc ι hb,mem_filter.mpr ⟨mem_univ _,fun _ => ⟨0,rfl⟩⟩⟩
  obtain ⟨d,hd,h⟩ := exists_min_image s (sumLoss Q (fun _ => id)) ne
  exact ⟨d,(mem_filter.mp hd).2,fun v e => h v (mem_filter.mpr ⟨mem_univ _,e⟩)⟩

theorem bit_terminal (X : Coordinate W (independent Q)) (h : Route X y p T s)
    {d₀ : Allocation ι B} (bit : binarySizes d₀)
    (minD : ∀ d : Allocation ι B, binarySizes d →
      sumLoss Q (fun _ => id) d₀ ≤ sumLoss Q (fun _ => id) d) (hz : 0 ≤ z) (hu : z ≤ 1)
    (ok : ∀ d : Allocation ι B, (Ω → ∀ i, Msg d i) → Prop)
    (allow : ∀ d (g : ∀ i, S i → Msg d i), ok d (collect g ∘ X.read))
    (fixed : ∀ d m, ok d m → ∀ w, ∃ g : ∀ i, S i → Msg d i,
      (fun v => m (X.put w v)) = collect g) :
    IsLeast (factorCosts W (s 0) p T B z (fun d m => binarySizes d ∧ ok d m))
      (z*H (independent Q) id + (1-z)*sumLoss Q (fun _ => id) d₀) := by
  have low : z*H (independent Q) id + (1-z)*sumLoss Q (fun _ => id) d₀ ∈
      lowerBounds (factorCosts W (s 0) p T B z (fun d m => binarySizes d ∧ ok d m)) := by
    rintro _ ⟨r,d,m,eq,_,⟨bd,hm⟩,rfl⟩
    apply last_lower X y r p T m h.ports _ h.fix _ _ hz hu
    · rw [eq]
      exact h.read
    intro w
    obtain ⟨g,e⟩ := fixed d m hm w
    rw [e]
    apply (minD d bd).trans
    have a := mutual_symm (independent Q) id (collect g)
    rw [cond_of_function _ (collect g) id (fun _ _ e => congrArg (collect g) e),sub_zero] at a
    rw [show cond (independent Q) id (collect g) = H (independent Q) id - H (independent Q) (collect g) by linarith only [a]]
    have eq : id = collect (fun i => (id : S i → S i)) := rfl
    rw [eq,collect_H,collect_H,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    exact loss_map (Q i) id (g i)
  let d := d₀
  obtain ⟨g,hg⟩ := best_labels Q (fun _ => id) d
  have r : sumLoss Q (fun _ => id) d₀ = H (independent Q) id - H (independent Q) (collect g) :=
    hg
  have u := last_upper X h (collect g) z
  rw [← r] at u
  have mem : through W s p T (collect g ∘ X.read) + z * H W (collect g ∘ X.read) ∈
      factorCosts W (s 0) p T B z (fun d m => binarySizes d ∧ ok d m) :=
    ⟨s,d,_,rfl,encodes X h _,⟨bit,allow d g⟩,rfl⟩
  exact ⟨(le_antisymm u (low mem)) ▸ mem,low⟩


#print axioms bit_terminal
end DelayedInformation.Blocks

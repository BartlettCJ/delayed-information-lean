import Uniform

/-! One coordinate per job. A proper subset of each group may support
the noise. Ties and arbitrary orders of observations are allowed. -/
noncomputable section
open Finset
namespace DelayedInformation.Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E A : ι → Type}
variable [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, AddCommGroup (A i)]
variable (P : ∀ i, Source (E i)) (e : ∀ i, E i ↪ A i) (d : ι → ℕ)

abbrev Hist (E A : ι → Type) := (∀ i, E i) × (∀ i, A i)

def replaceAt (t : ℕ) (w : Hist E A) (i : ι) : A i :=
  if d i < t then e i (w.1 i) else w.2 i - e i (w.1 i)

def port (E : ι → Type) (d : ι → ℕ) (t : ℕ) (w : Hist E A) (i : ι) : A i :=
  if d i = t then w.2 i else 0

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem swap_step (t : ℕ) (x z : Hist E A) (p : port E d t x = port E d t z) :
    replaceAt e d t x = replaceAt e d t z ↔ replaceAt e d (t+1) x = replaceAt e d (t+1) z := by
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro i
  rcases lt_trichotomy (d i) t with a|a|a
  · simp [replaceAt,a,show d i < t+1 by omega]
  · have b : x.2 i = z.2 i := by simpa [port,a] using congrFun p i
    simp [replaceAt,a,b]
  · simp [replaceAt,show ¬d i < t by omega,show ¬d i < t+1 by omega]

omit [∀ i, DecidableEq (E i)] [∀ i, DecidableEq (A i)] in
theorem translation_route {T : ℕ} (last : ∀ i, d i ≤ T) :
    Route (errors (independent P) (∀ i, A i)) Prod.snd (port E d) T (replaceAt e d) := by
  have end_eq (x z : Hist E A) :
      replaceAt e d (T+1) x = replaceAt e d (T+1) z ↔ x.1 = z.1 := by
    simp only [funext_iff,replaceAt,show ∀ i, d i < T+1 from fun i => Nat.lt_succ_of_le (last i),
      if_true,EmbeddingLike.apply_eq_iff_eq]
  refine ⟨?_,?_,fun _ _ => rfl,⟨?_,?_⟩,?_,?_⟩
  · intro t x z h
    funext i
    simp only [port,h]
  · intro x z h a
    change x.1 = z.1
    funext i
    apply (e i).injective
    have b := congrFun h i
    simpa [replaceAt,a] using b
  · intro t _ x z h a
    exact (swap_step e d t x z a).mp h
  · intro x z h a
    exact (end_eq x z).mp ((swap_step e d T x z a).mp h)
  · intro t _ x z h a
    exact (swap_step e d t x z a).mpr h
  · intro x z h a
    exact (swap_step e d T x z a).mpr ((end_eq x z).mpr h)

def localMessage {B : ℕ} (b : Allocation ι B) (m : Hist E A → ∀ i, Msg b i) : Prop :=
  ∀ i x z, replaceAt e d 0 x i = replaceAt e d 0 z i → x.2 i = z.2 i → m x i = m z i

theorem theorem3 {T B : ℕ} (last : ∀ i, d i ≤ T) (hb : 1 ≤ B)
    {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) :
    let W := world (independent P) (∀ i, A i)
    let x := replaceAt e d 0
    let y := port (A:=A) E d
    let h := H (independent P) id
    IsLeast (terminalCosts W x y T B z) (z*h+(1-z)*loss (independent P) id (Fin B)) ∧
    IsLeast (factorCosts W x y T B z (localMessage e d))
      (z*h+(1-z)*aggregate P (fun _ => id) B) := by
  have route := translation_route P e d last
  refine ⟨joint_terminal _ route hb hz hu.le,
    factor_terminal P _ route hb hz hu.le (localMessage e d) ?_ ?_⟩
  · intro b g i x v h a
    have eq : e i (x.1 i) = e i (v.1 i) := by simpa [replaceAt,a] using h
    exact congrArg (g i) ((e i).injective eq)
  · intro b m hm w
    let g := fun i (v : E i) => m (Function.update w.1 i v,w.2) i
    refine ⟨g,?_⟩
    funext v i
    apply hm i
    · simp [replaceAt,errors]
    · rfl

theorem theorem3_separate {T B : ℕ} (last : ∀ i, d i ≤ T) (hb : 1 ≤ B)
    {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) :
    let W := world (independent P) (∀ i, A i)
    let x := replaceAt e d 0
    let y := port (A:=A) E d
    let h := H (independent P) id
    ∃ (b : Allocation ι B) (g : ∀ i, E i → Msg b i),
      (∀ t i (u v : Hist E A), replaceAt e d t u i = replaceAt e d t v i →
        y t u i = y t v i → replaceAt e d (t+1) u i = replaceAt e d (t+1) v i) ∧
      (through W (replaceAt e d) y T (fun w i => g i (w.1 i)) +
        z * H W (fun w i => g i (w.1 i))) ∈ factorCosts W x y T B z (localMessage e d) ∧
      through W (replaceAt e d) y T (fun w i => g i (w.1 i)) +
        z * H W (fun w i => g i (w.1 i)) = z*h + (1-z)*aggregate P (fun _ => id) B := by
  dsimp only
  have route := translation_route P e d last
  obtain ⟨b,hb'⟩ := aggregate_attained P hb
  obtain ⟨g,hg⟩ := best_labels P (fun _ => id) b
  have upper := last_upper (errors (independent P) (∀ i, A i)) route (collect g) z
  have opt : aggregate P (fun _ => id) B = H (independent P) id - H (independent P) (collect g) :=
    hb'.trans hg
  rw [← opt] at upper
  let W := world (independent P) (∀ i, A i)
  let m := fun (w : Hist E A) i => g i (w.1 i)
  have mem : through W (replaceAt e d) (port E d) T m + z * H W m ∈
      factorCosts W (replaceAt e d 0) (port E d) T B z (localMessage e d) := by
    refine ⟨replaceAt e d,b,_,rfl,encodes _ route (collect g),?_,rfl⟩
    intro i x v h a
    have eq : e i (x.1 i) = e i (v.1 i) := by simpa [replaceAt,a] using h
    exact congrArg (g i) ((e i).injective eq)
  refine ⟨b,g,?_,mem,le_antisymm upper ((theorem3 P e d last hb hz hu).2.2 mem)⟩
  intro t i u v h a
  rcases lt_trichotomy (d i) t with hd|hd|hd
  · simpa only [replaceAt, hd, show d i < t+1 by omega, if_true] using h
  · have obs : u.2 i = v.2 i := by simpa [port,hd] using a
    have eq : e i (u.1 i) = e i (v.1 i) := by simpa [replaceAt,hd,obs] using h
    simpa [replaceAt,show d i < t+1 by omega] using eq
  · simpa only [replaceAt,show ¬d i < t by omega,show ¬d i < t+1 by omega,if_false] using h

#print axioms translation_route
#print axioms theorem3
#print axioms theorem3_separate
end DelayedInformation.Blocks

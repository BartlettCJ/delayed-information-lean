import BitTerminal

/-! Theorems 6 and 7 together, with attained costs. The same constant
works for arbitrary translated supports, port orders and reset prices. -/
noncomputable section
open Real Finset
namespace DelayedInformation.Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable (P : ∀ i, Source (X i))

def gapMain (n : ℕ) := (totalSd P - √(totalVar P)) * √((n:ℝ)/(2*π)) -
    ((Fintype.card ι:ℝ)-1) * log 2/2

omit [DecidableEq ι] in
theorem gap_formula (n : ℕ) : sepMain P n - jointMain P n = gapMain P n := by
  unfold gapMain sepMain jointMain gaussianTerm
  ring

variable {n : ℕ} {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, AddCommGroup (A i)] (e : ∀ i, Block n (X i) ↪ A i) (d : ι → ℕ)

theorem binary_min {T B : ℕ} (last : ∀ i, d i ≤ T) (hb : 1 ≤ B)
    {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) :
    let W := world (independent (blocks P n)) (∀ i, A i)
    let x := replaceAt e d 0
    let y := port (A:=A) (fun i => Block n (X i)) d
    ∃ b : Allocation ι B, binarySizes b ∧
      (∀ a : Allocation ι B, binarySizes a →
        sumLoss (blocks P n) (fun _ => id) b ≤ sumLoss (blocks P n) (fun _ => id) a) ∧
      IsLeast (factorCosts W x y T B z (fun a m => binarySizes a ∧ localMessage e d a m))
        (z*H (independent (blocks P n)) id + (1-z)*sumLoss (blocks P n) (fun _ => id) b) := by
  obtain ⟨b,hb,h⟩ := bits_attained (blocks P n) hb
  have route := translation_route (blocks P n) e d last
  refine ⟨b,hb,h,bit_terminal (blocks P n) _ route hb h hz hu.le (localMessage e d) ?_ ?_⟩
  · intro b g i x v h a
    have eq : e i (x.1 i) = e i (v.1 i) := by simpa [replaceAt,a] using h
    exact congrArg (g i) ((e i).injective eq)
  · intro b m hm w
    let g := fun i (v : Block n (X i)) => m (Function.update w.1 i v,w.2) i
    refine ⟨g,?_⟩
    funext v i
    apply hm i
    · simp [replaceAt,errors]
    · rfl


def CostExpansion (T : ℕ) (z K : ℝ) : Prop :=
  let B := criticalSize P n
  let W := world (independent (blocks P n)) (∀ i, A i)
  let x := replaceAt e d 0
  let y := port (A:=A) (fun i => Block n (X i)) d
  let base := z*(n*jobEntropy P)
  let err := (1-z)*(K/√(n:ℝ))
  ∃ j s b : ℝ,
    IsLeast (terminalCosts W x y T B z) j ∧
    IsLeast (factorCosts W x y T B z (localMessage e d)) s ∧
    IsLeast (factorCosts W x y T B z (fun a m => binarySizes a ∧ localMessage e d a m)) b ∧
    |j - (base+(1-z)*jointMain P n)| ≤ err ∧
    |s - (base+(1-z)*sepMain P n)| ≤ err ∧
    |b - (base+(1-z)*sepMain P n)| ≤ err ∧
    |s-j-(1-z)*gapMain P n| ≤ err ∧ |b-j-(1-z)*gapMain P n| ≤ err

theorem price_errors {x y u a b z p q K : ℝ} (hz : z < 1)
    (hx : |x-a| ≤ p) (hy : b-q ≤ y) (hu : y ≤ u) (hl : u ≤ b+q)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : K = p+q) (base : ℝ) :
    |base+(1-z)*x - (base+(1-z)*a)| ≤ (1-z)*K ∧
    |base+(1-z)*y - (base+(1-z)*b)| ≤ (1-z)*K ∧
    |base+(1-z)*u - (base+(1-z)*b)| ≤ (1-z)*K ∧
    |base+(1-z)*y-(base+(1-z)*x)-(1-z)*(b-a)| ≤ (1-z)*K ∧
    |base+(1-z)*u-(base+(1-z)*x)-(1-z)*(b-a)| ≤ (1-z)*K := by
  subst K
  have w := sub_pos.mpr hz
  obtain ⟨v,t⟩ := abs_le.mp hx
  have A := mul_le_mul_of_nonneg_left v w.le
  have B := mul_le_mul_of_nonneg_left t w.le
  have C := mul_le_mul_of_nonneg_left hy w.le
  have D := mul_le_mul_of_nonneg_left hu w.le
  have E := mul_le_mul_of_nonneg_left hl w.le
  have F := mul_nonneg w.le hp
  have G := mul_nonneg w.le hq
  simp only [abs_le]
  repeat' constructor
  all_goals linarith only [A,B,C,D,E,F,G]

variable [Nonempty ι]

theorem theorem6_corollary7 (s : ∀ i, 0 < variance (P i) id) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    ∀ {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, AddCommGroup (A i)]
      (e : ∀ i, Block n (X i) ↪ A i) (d : ι → ℕ) (T : ℕ), (∀ i, d i ≤ T) →
      ∀ z : ℝ, 0 ≤ z → z < 1 → CostExpansion P e d T z K := by
  obtain ⟨C,hc,c⟩ := joint_expansion P s
  obtain ⟨D,hd,w⟩ := separate_expansion P s
  refine ⟨C+D,add_nonneg hc hd,⌈(C+D)^2⌉₊+1,by omega,?_⟩
  intro n hn A f u g e d T last z hz hu
  have pos : 1 ≤ n := by omega
  have le : C+D ≤ √(n:ℝ) := le_sqrt_of_sq_le ((Nat.le_ceil _).trans
    (Nat.cast_le.mpr (show ⌈(C+D)^2⌉₊ ≤ n by omega)))
  have j := c n pos ((le_add_of_nonneg_right hd).trans le)
  obtain ⟨l,a,bit,r⟩ := w n pos ((le_add_of_nonneg_left hc).trans le)
  have hm : 1 ≤ criticalSize P n := states_pos _
  obtain ⟨b,_,minB,mB⟩ := binary_min P e d last hm hz hu
  obtain ⟨mJ,mS⟩ := theorem3 (blocks P n) e d last hm hz hu
  refine ⟨_,_,_,mJ,mS,mB,?_⟩
  rw [array_h,← gap_formula]
  exact price_errors hu j (le_aggregate _ _ hm _ l) (aggregate_le _ _ b)
    ((minB a bit).trans r) (by positivity) (by positivity) (add_div _ _ _) _

theorem equal_laws {Ω : Type} [Fintype Ω] [DecidableEq Ω] (Q : Source Ω) (j n : ℕ) :
    let R : ∀ _ : Fin j, Source Ω := fun _ => Q
    let σ := √(variance Q id)
    let δ := n*((j:ℝ)*H Q id) - log (states (n*((j:ℝ)*H Q id)))
    jobEntropy R = j*H Q id ∧
    jointMain R n = σ*√((j:ℝ)*n/(2*π)) - log 2/2 + δ/2 ∧
    sepMain R n = j*σ*√((n:ℝ)/(2*π)) - j*log 2/2 + δ/2 ∧
    gapMain R n = ((j:ℝ)-√(j:ℝ))*σ*√((n:ℝ)/(2*π)) - ((j:ℝ)-1)*log 2/2 := by
  dsimp only
  simp only [jobEntropy,jointMain,sepMain,roundDeficit,criticalSize,gaussianTerm,gapMain,
    totalSd,totalVar,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_assoc (j:ℝ) (n:ℝ),sqrt_mul (Nat.cast_nonneg j)]
  exact ⟨trivial,by ring,by ring,by ring⟩

#print axioms equal_laws
#print axioms theorem6_corollary7
end DelayedInformation.Blocks

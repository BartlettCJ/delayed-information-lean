import Prediction

/-! An arbitrary noisy channel. Index none carries an independent
random seed. Its encoder and test channel are constant in that seed. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {ι D Y : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype Y] [DecidableEq Y]
variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable (P : ∀ i, Source (X i)) (K : (∀ i, X i) → Y → ℝ)

def withSeed (X : ι → Type) (D : Type) : Option ι → Type
  | none => D
  | some i => X i

instance seedFin : ∀ i, Fintype (withSeed X D i)
  | none => ‹Fintype D›
  | some i => inferInstanceAs (Fintype (X i))

instance seedDec : ∀ i, DecidableEq (withSeed X D i)
  | none => ‹DecidableEq D›
  | some i => inferInstanceAs (DecidableEq (X i))

def seeded (W : Source D) : ∀ i, Source (withSeed X D i)
  | none => W
  | some i => P i

def accessInput (X : ι → Type) (D : Type) : Access (withSeed X D)
  | none => fun _ _ => True
  | some _ => Eq

def decodeSeed (g : (∀ i, X i) → D → Y) (a : ∀ i, withSeed X D i) : Y :=
  g (fun i => a (some i)) (a none)

def splitSeed (X : ι → Type) (D : Type) : (∀ i, withSeed X D i) ≃ (∀ i, X i) × D where
  toFun a := (fun i => a (some i),a none)
  invFun z := fun i => match i with
    | none => z.2
    | some j => z.1 j
  left_inv a := by funext i; cases i <;> rfl
  right_inv _ := rfl

omit [∀ i, DecidableEq (X i)] [DecidableEq D] [Fintype Y] [DecidableEq Y] in
theorem seed_mass (W : Source D) (z : ∀ i, withSeed X D i) :
    (independent (seeded P W)).p z = (cross (independent P) W).p (splitSeed X D z) := by
  change (∏ i, (seeded P W i).p (z i)) = (∏ i, (P i).p (z (some i))) * W.p (z none)
  rw [Fintype.prod_option,mul_comm]
  rfl

theorem theorem8_channel (hk : Stoch K) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (W : Source S)
      (g : (∀ i, X i) → S → Y), (∀ x, mass W (g x) = K x) ∧
      ∀ r : ℝ, 0 ≤ r → Prediction (seeded P W) (decodeSeed g) (accessInput X S) r ∧
        Prediction (X:=fun _ : Unit => (∀ i, X i) × S) (fun _ => cross (independent P) W)
          (fun a => g (a ()).1 (a ()).2) (fun _ a b => a.1 = b.1) r := by
  obtain ⟨S,fin,de,W,g,_,h⟩ := lemma2 (independent P) K hk
  refine ⟨S,fin,de,W,g,h.law,fun r hr => ⟨?_,?_⟩⟩
  · apply theorem8 _ _ _ _ hr
    intro i x
    cases i
    · trivial
    · rfl
  · exact theorem8_joint (cross (independent P) W) Prod.fst (fun a => g a.1 a.2) hr

/-- Relevance for the observation and auxiliary drawn independently given the input. -/
def channelValue {A V : Type} [Fintype A] [Fintype V]
    (prior : Source A) (K : A → Y → ℝ) (Q : A → V → ℝ) : ℝ :=
  (∑ y, negMulLog (∑ a, prior.p a * K a y)) + (∑ u, negMulLog (out prior Q u)) -
    ∑ y, ∑ u, negMulLog (∑ a, prior.p a * K a y * Q a u)

def channelPoints : Set Point :=
  {p | ∃ (V : ι → Type) (_ : ∀ i, Fintype (V i)) (Q : Family X V),
    legal Q ∧ p = (rate (independent P) (together Q),
      channelValue (independent P) K (together Q))}

omit [∀ i, DecidableEq (X i)] [DecidableEq D] in
theorem seeded_product_point (hk : Stoch K) (W : Source D) (g : (∀ i, X i) → D → Y)
    (law : ∀ x, mass W (g x) = K x) {V : Option ι → Type} [∀ i, Fintype (V i)]
    (Q : Family (withSeed X D) V) (legalQ : legal Q) (blindQ : blind (accessInput X D) Q) :
    pt (independent (seeded P W)) (decodeSeed g) (together Q) =
      (rate (independent P) (together (fun i => Q (some i))),
       channelValue (independent P) K (together (fun i => Q (some i)))) := by
  classical
  have nonempty : Nonempty D := by
    rcases isEmpty_or_nonempty D with h | h
    · letI := h
      exact False.elim (by simpa using W.total)
    · exact h
  let a := Classical.choice nonempty
  let ν := Q none a
  have constant (d : D) : Q none d = ν := blindQ none d a trivial
  have norm : ∑ v, ν v = 1 := (legalQ none a).2
  let prior := independent P
  let q := together (X:=X) (V:=fun i => V (some i)) (fun i => Q (some i))
  have legalq : Stoch q := joint_kernel _ (fun i => legalQ (some i))
  let S := independent (seeded P W)
  let J y u := ∑ x, prior.p x * K x y * q x u
  have seedOut : out W (Q none) = ν := by
    funext v
    simp only [out, constant, ← sum_mul, W.total, one_mul]
  apply Prod.ext
  · have seedRate : rate W (Q none) = 0 := by
      simp only [rate,seedOut,constant,← sum_mul,W.total,one_mul,sub_self]
    simp only [pt,rate_product _ Q legalQ,rate_product P _ (fun i => legalQ (some i)),
      Fintype.sum_option,seeded,seedRate,zero_add]
  · have avgLaw (b : (∀ i, X i) → Y → ℝ) :
        (∑ z, S.p z * b (fun i => z (some i)) (decodeSeed g z)) =
          ∑ x, prior.p x * ∑ y, K x y * b x y := by
      rw [← simulated_avg prior W K g law b]
      apply Fintype.sum_equiv (splitSeed X D)
      intro z
      rw [seed_mass]
      rfl
    have obsMass (y : Y) : mass S (decodeSeed g) y = ∑ x, prior.p x * K x y := by
      simpa only [mass,cell,sum_filter,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq'] using
        avgLaw (fun _ v => if v = y then 1 else 0)
    have jointMass (y : Y) (v : ∀ i, V i) :
        DelayedInformation.joint S (decodeSeed g) (together Q) y v =
          ν (v none) * J y (fun i => v (some i)) := by
      have fiber := avgLaw (fun x b => if b = y then q x (fun i => v (some i)) else 0)
      simp only [mul_ite,mul_zero,Fintype.sum_ite_eq',← mul_assoc] at fiber
      simp only [DelayedInformation.joint,cell,sum_filter,together,Fintype.prod_option,constant]
      change (∑ z, if decodeSeed g z = y then S.p z *
        (ν (v none) * q (fun i => z (some i)) (fun i => v (some i))) else 0) =
          ν (v none) * ∑ x, prior.p x * K x y * q x (fun i => v (some i))
      rw [← fiber,mul_sum]
      simp only [mul_ite,mul_zero]
      exact sum_congr rfl fun z _ => by split <;> ring
    have auxMass (v : ∀ i, V i) :
        out S (together Q) v = ν (v none) * out prior q (fun i => v (some i)) := by
      rw [output_product, Fintype.prod_option, output_product]
      exact congrArg (· * _) (congrFun seedOut (v none))
    have ent (F : (∀ i, V (some i)) → ℝ) :
        (∑ v : ∀ i, V i, negMulLog (ν (v none) * F (fun i => v (some i)))) =
          (∑ u, negMulLog (F u)) + (∑ u, F u) * ∑ v, negMulLog (ν v) := by
      rw [← Equiv.sum_comp Equiv.piOptionEquivProd.symm]
      simp only [Fintype.sum_prod_type,Equiv.piOptionEquivProd,Equiv.coe_fn_symm_mk,
        Option.casesOn,negMulLog_mul,sum_add_distrib,← mul_sum,← sum_mul,norm,one_mul]
      ring
    have jointTotal (y : Y) : ∑ u, J y u = ∑ x, prior.p x * K x y := by
      unfold J
      rw [sum_comm]
      simp only [← mul_sum, fun x => (legalq x).2, mul_one]
    have total : ∑ y, ∑ x, prior.p x * K x y = 1 := by
      rw [sum_comm]
      simp only [← mul_sum, fun x => (hk x).2, mul_one, prior.total]
    have auxTotal : ∑ u, out prior q u = 1 := by
      unfold out
      rw [sum_comm]
      simp only [← mul_sum, fun x => (legalq x).2, mul_one, prior.total]
    change value S (decodeSeed g) (together Q) = channelValue prior K q
    simp only [value,H,residual,obsMass,auxMass,jointMass,ent,auxTotal,jointTotal,
      sum_add_distrib,← sum_mul,total,one_mul,channelValue]
    dsimp only [J]
    ring

omit [∀ i, DecidableEq (X i)] [DecidableEq D] in
theorem seeded_points (hk : Stoch K) (W : Source D) (g : (∀ i, X i) → D → Y)
    (law : ∀ x, mass W (g x) = K x) :
    allowed (seeded P W) (decodeSeed g) (accessInput X D) = channelPoints P K := by
  ext p
  constructor
  · rintro ⟨V,fin,Q,hq,b,hp⟩
    exact ⟨fun i => V (some i),fun i => fin (some i),fun i => Q (some i),
      fun i => hq (some i),hp.symm.trans (seeded_product_point P K hk W g law Q hq b)⟩
  · rintro ⟨V,fin,Q,hq,rfl⟩
    let Q' : Family (withSeed X D) (withSeed V Unit)
      | none => fun _ _ => 1
      | some i => Q i
    have h' : legal Q' := by
      intro i
      cases i with
      | none => intro d; exact ⟨fun _ => zero_le_one, by simp [Q',withSeed]⟩
      | some i => exact hq i
    have b : blind (accessInput X D) Q' := by
      intro i x z e
      cases i with
      | none => rfl
      | some i => exact congrArg (Q i) e
    exact ⟨_,seedFin,Q',h',b,seeded_product_point P K hk W g law Q' h' b⟩

omit [∀ i, DecidableEq (X i)] [DecidableEq D] in
theorem seeded_curve (hk : Stoch K) (W : Source D) (g : (∀ i, X i) → D → Y)
    (law : ∀ x, mass W (g x) = K x) (r : ℝ) :
    best (allowed (seeded P W) (decodeSeed g) (accessInput X D)) r =
      best (channelPoints P K) r :=
  congrArg (fun points => best points r) (seeded_points P K hk W g law)

theorem theorem8_noisy (hk : Stoch K) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (W : Source S)
      (g : (∀ i, X i) → S → Y), (∀ x, mass W (g x) = K x) ∧
      ∀ r : ℝ, 0 ≤ r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        ∃ w : ℝ, IsGreatest (visible (seeded P W) (decodeSeed g) (accessInput X S) n
                   (states (n*r))) w ∧
          n * best (channelPoints P K) r - C * √(n:ℝ) ≤ w ∧
            w ≤ n * best (channelPoints P K) r := by
  obtain ⟨S,fin,de,W,g,law,h⟩ := theorem8_channel P K hk
  refine ⟨S,fin,de,W,g,law,fun r hr => ?_⟩
  simpa only [Prediction,seeded_curve P K hk W g law r] using (h r hr).1

#print axioms seed_mass
#print axioms theorem8_channel
#print axioms channelValue
#print axioms channelPoints
#print axioms seeded_product_point
#print axioms seeded_points
#print axioms seeded_curve
#print axioms theorem8_noisy
end DelayedInformation.Blocks

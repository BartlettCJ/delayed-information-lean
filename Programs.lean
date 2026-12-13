import Tariff

/-! Any live scheduling constraints may be used. A live choice x fixes
the live reset and storage charges, and the room left over at every cut. -/
noncomputable section
open Finset
namespace DelayedInformation.Ledger

variable {I A : Type} [Fintype I]

structure Calendar (I A : Type) where
  T : ℕ
  date : I → ℕ
  within : ∀ i, date i < T
  c : ℕ → ℝ
  h : ℕ → ℝ
  hc : ∀ t < T, 0 ≤ c t
  hh : ∀ t < T, 0 ≤ h t
  live : A → Prop
  base : A → ℝ
  room : A → ℕ → ℝ

variable (p : Calendar I A)

def total (k : A → I → ℝ) (x : A) (q : ℕ → ℝ) :=
  p.base x + cost p.T p.c p.h (arrivals p.date (k x)) q

def feasible (k : A → I → ℝ) (x : A) (q : ℕ → ℝ) : Prop :=
  p.live x ∧ Valid p.T (p.room x) (arrivals p.date (k x)) q

structure Opt (k : A → I → ℝ) (x : A) (q : ℕ → ℝ) : Prop where
  ok : feasible p k x q
  best : ∀ y r, feasible p k y r → total p k x q ≤ total p k y r

/-- Reduction to minimal admissions, for any schedule with excess admissions. -/
theorem normalize (x : A) (b k : I → ℝ) (q : ℕ → ℝ)
    (nn : ∀ i, 0 ≤ k i) (hk : ∀ i, k i ≤ b i)
    (v : Valid p.T (p.room x) (arrivals p.date b) q) :
    ∃ r, Valid p.T (p.room x) (arrivals p.date k) r ∧
      cost p.T p.c p.h (arrivals p.date k) r ≤ cost p.T p.c p.h (arrivals p.date b) q := by
  obtain ⟨r,e,h⟩ := saving v (arrivals_mono p.date hk) (arrivals_nn p.date nn)
    p.c p.h (fun _ => 0) p.hh p.hc (fun _ _ => le_rfl)
  exact ⟨r,e,by simpa using h⟩

variable {F G : A → I → ℝ} {x y : A} {q r : ℕ → ℝ}

/-- Quantitative comparison of the two calendar programmes. The lower sum uses a local optimum y,
while the upper sum uses a joint optimum x. F and G here are the associated
minimum admissions, in block units. -/
theorem comparison (nn : ∀ z, p.live z → ∀ i, 0 ≤ F z i)
    (le : ∀ z, p.live z → ∀ i, F z i ≤ G z i)
    (u : Opt p F x q) (v : Opt p G y r) :
    (∑ i, tariff p.T p.c (p.date i) * (G y i-F y i)) ≤ total p G y r - total p F x q ∧
    total p G y r - total p F x q ≤ ∑ i, p.c (p.date i) * (G x i-F x i) := by
  obtain ⟨s,hs,lo⟩ := saving v.ok.2 (arrivals_mono p.date (le y v.ok.1))
    (arrivals_nn p.date (nn y v.ok.1)) p.c p.h (tariff p.T p.c) p.hh
    (fun _ ht => tariff_le p.c le_rfl ht) (increasing p.c)
  obtain ⟨ht,hi⟩ := immediate u.ok.2 (arrivals_mono p.date (le x u.ok.1)) p.c p.h
  rw [prices _ _ p.within] at lo hi
  have a := u.best y s ⟨v.ok.1,hs⟩
  have b := v.best x q ⟨u.ok.1,ht⟩
  unfold total at a b ⊢
  exact ⟨by linarith only [a,lo],by linarith only [b,hi]⟩

theorem same_optimum (nn : ∀ z, p.live z → ∀ i, 0 ≤ F z i)
    (le : ∀ z, p.live z → ∀ i, F z i ≤ G z i)
    (pos : ∀ t < p.T, 0 < p.c t)
    (u : Opt p F x q) (v : Opt p G y r) :
    total p G y r = total p F x q ↔ ∃ z s, Opt p F z s ∧ ∀ i, F z i = G z i := by
  have h := comparison p nn le u v
  have hp i := tariff_positive p.c pos (p.date i) (p.within i)
  have a i := mul_nonneg (hp i).le (sub_nonneg.mpr (le y v.ok.1 i))
  have ge := (sum_nonneg (s:=univ) fun i _ => a i).trans h.1
  constructor
  · intro eq
    have z := le_antisymm (h.1.trans (sub_nonpos.mpr eq.le))
      (sum_nonneg fun i _ => a i)
    have e (i : I) : F y i = G y i :=
      (sub_eq_zero.mp ((mul_eq_zero.mp
        ((sum_eq_zero_iff_of_nonneg (fun j _ => a j)).mp z i (mem_univ _))).resolve_left
          (hp i).ne')).symm
    refine ⟨y,r,⟨?_,?_⟩,e⟩
    · unfold feasible
      rw [funext e]
      exact v.ok
    · intro w s he
      have d : total p F y r = total p G y r := by unfold total; rw [funext e]
      exact d.le.trans (eq.le.trans (u.best w s he))
  · rintro ⟨w,s,o,e⟩
    have up := (comparison p nn le o v).2
    simp only [e,sub_self,mul_zero,sum_const_zero] at up
    exact le_antisymm ((sub_nonpos.mp up).trans (o.best x q u.ok)) (sub_nonneg.mp ge)

#print axioms normalize
#print axioms comparison
#print axioms same_optimum
end DelayedInformation.Ledger

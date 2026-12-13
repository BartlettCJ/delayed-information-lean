import MomentsIID

/-! A single uniformly random finite table for all prefix lengths. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

abbrev Word (b : ℕ) := Fin b → Bool

def fairWord (l : ℕ) : Source (Word l) where
  p _ := (2^l:ℝ)⁻¹
  pos _ := by positivity
  total := by
    simp [Word,Fintype.card_fun,mul_inv_cancel₀ (by positivity : (2:ℝ)^l ≠ 0)]

def initialBits {b l : ℕ} (h : b ≤ l) (w : Word l) : Word b := fun j => w (Fin.castLE h j)

theorem shorten {a b l : ℕ} (ha : a ≤ l) (hb : b ≤ l) (e : a ≤ b)
    {x y : Word l} (h : initialBits hb x = initialBits hb y) : initialBits ha x = initialBits ha y :=
  funext fun i => congrFun h (Fin.castLE e i)

theorem prefix_mass {b l : ℕ} (h : b ≤ l) (u : Word b) :
    mass (fairWord l) (initialBits h) u = (2^b:ℝ)⁻¹ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  let e : Word (b+m) ≃ Word b × Word m := (Fin.appendEquiv b m).symm
  have r : (∑ w : Word (b+m), if initialBits h w = u then (fairWord (b+m)).p w else 0) =
      ∑ z : Word b × Word m, if z.1 = u then (2^(b+m):ℝ)⁻¹ else 0 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [mass,cell,sum_filter,r,Fintype.sum_prod_type]
  simp [Word,Fintype.card_fun,← ite_sum_zero,pow_add]

abbrev Table (V : Type) (l : ℕ) := V → Word l

variable {V : Type} [Fintype V] [DecidableEq V] {l b : ℕ}

def randomTable (V : Type) [Fintype V] [DecidableEq V] (l : ℕ) : Source (Table V l) :=
  independent fun _ => fairWord l

def readTable (h : b ≤ l) (g : Table V l) (v : V) := initialBits h (g v)

theorem pair_collision (h : b ≤ l) (v u : V) (ne : v ≠ u) :
    avg (randomTable V l) (fun g => if readTable h g v = readTable h g u then 1 else 0) =
      (2^b:ℝ)⁻¹ := by
  have eq := fresh (X:=fun _ : V => Word l) (fun _ => fairWord l) v
    (fun g => if readTable h g v = readTable h g u then 1 else (0:ℝ))
  have m (g : Table V l) :
      (∑ w, (fairWord l).p w * (if readTable h (Function.update g v w) v =
          readTable h (Function.update g v w) u then 1 else 0)) = (2^b:ℝ)⁻¹ := by
    simpa only [mass,cell,sum_filter,readTable,Function.update_self,
      Function.update_of_ne ne.symm,mul_ite,mul_one,mul_zero] using prefix_mass h (initialBits h (g u))
  simp_rw [m] at eq
  exact eq.symm.trans (avg_const (randomTable V l) _)

#print axioms pair_collision
end DelayedInformation.Blocks


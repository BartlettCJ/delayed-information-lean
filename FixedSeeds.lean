import InformationTail

/-! Conditioning on the design means averaging over fixed machines. -/
noncomputable section
open Finset Real
namespace DelayedInformation.Blocks

variable {Ω A B D : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
variable (P : Source Ω) (R : Source D) (a : Ω × D → A) (b : Ω × D → B)

omit [Fintype A] in
theorem with_seed_mass (x : A) (d : D) :
    mass (cross P R) (a &ₘ Prod.snd) (x,d) =
      mass P (fun z => a (z,d)) x * R.p d := by
  simp only [mass,cell,sum_filter,Fintype.sum_prod_type,cross,pair,Prod.mk.injEq,
    sum_mul,ite_mul,zero_mul]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single d]
  · simp
  · intro u _ ne
    simp [ne]
  · simp

omit [Fintype A] [Fintype B] in
theorem with_seed_info (z : Ω × D) :
    ci (cross P R) a (b &ₘ Prod.snd) z =
      ci P (fun x => a (x,z.2)) (fun x => b (x,z.2)) z.1 := by
  have e : surprise (cross P R) (a &ₘ b &ₘ Prod.snd) z =
      surprise (cross P R) ((a &ₘ b) &ₘ Prod.snd) z :=
    surprise_same _ _ _ (by simp [pair,and_assoc]) _
  rw [ci_eq,ci_eq,e]
  obtain ⟨x,d⟩ := z
  unfold surprise
  erw [with_seed_mass P R (a &ₘ b) (a (x,d),b (x,d)) d,with_seed_mass P R b (b (x,d)) d]
  let A' := fun x => a (x,d)
  let B' := fun x => b (x,d)
  erw [log_mul (mass_here P (A' &ₘ B') x).ne' (R.pos d).ne',
    log_mul (mass_here P B' x).ne' (R.pos d).ne']
  simp only [pair,A',B']
  ring

theorem with_seed_cond :
    cond (cross P R) a (b &ₘ Prod.snd) =
      avg R (fun d => cond P (fun x => a (x,d)) (fun x => b (x,d))) := by
  rw [← ci_avg,avg_cross]
  simp_rw [with_seed_info,← ci_avg]
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem with_seed_entropy :
    cond (cross P R) a Prod.snd = avg R (fun d => H P (fun x => a (x,d))) := by
  have h := with_seed_cond P R a (fun _ => ())
  simp_rw [cond_const] at h
  exact (cond_equiv _ _ _ (by simp [pair])).trans h

omit [Fintype A] in
theorem first_info (f : Ω → A) (z : Ω × D) :
    ci (cross P R) (firstY f) Prod.snd z = surprise P f z.1 := by
  have e : mass (cross P R) Prod.snd z.2 = R.p z.2 := by
    simp only [mass,cell,sum_filter,cross,Fintype.sum_prod_type,sum_ite_eq',
      mem_univ,if_true,← sum_mul,P.total,one_mul]
  rw [ci_eq]
  unfold surprise
  erw [with_seed_mass P R (firstY f) (f z.1) z.2,e,
    log_mul (mass_here P f z.1).ne' (R.pos _).ne']
  ring

#print axioms with_seed_cond
end DelayedInformation.Blocks

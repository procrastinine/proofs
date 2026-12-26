import Kpz.Fluctuation.PredictionMap

/-!
# The physical spins in an increment

The increment has zero partial trace. After expanding in matrix
units on the new site, we can therefore replace each unit by its
traceless part.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

def spin (a b : Fin d) := eu a b - ntr (eu a b) • (1 : Mat (Fin d))

lemma spin_centered (a b : Fin d) : ntr (spin a b) = 0 := by
  rw [spin,ntr_sub,ntr_smul,ntr_one,mul_one,sub_self]

omit [Nonempty α] [NeZero d] in
lemma expand_pair (Y : Pair α d) :
    ∑ a, ∑ b, auxHom α (Fin d) (ent Y a b) * siteHom α (Fin d) (eu a b) = Y := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [auxHom_apply,siteHom_apply,← mul_kronecker_mul,Matrix.one_mul,
    Matrix.sum_apply,kronecker_apply,ent_apply,eu_apply,ite_and,mul_ite,mul_one,mul_zero]
  simp

omit [Nonempty α] [NeZero d] in
lemma residual_sum {ι : Type} (s : Finset ι) (Y : ι → Pair α d) :
    residual (∑ i ∈ s, Y i) = ∑ i ∈ s, residual (Y i) := by
  let L : Pair α d →ₗ[ℂ] Pair α d := {
    toFun := residual
    map_add' := fun A B => by
      rw [residual,ptrS_add,map_add,residual,residual]; abel
    map_smul' := fun c A => by
      rw [residual,ptrS_smul,map_smul,residual,RingHom.id_apply,smul_sub] }
  exact map_sum L Y s

omit [Nonempty α] [NeZero d] in
lemma residual_simple (M : Mat α) (a b : Fin d) :
    residual (auxHom α (Fin d) M * siteHom α (Fin d) (eu a b)) =
      auxHom α (Fin d) M * siteHom α (Fin d) (spin a b) := by
  rw [residual,aux_mul_ptrS,ptrS_siteHom,Matrix.mul_smul,Matrix.mul_one,map_smul,spin,
    map_sub,map_smul,map_one,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,ntr]

omit [Nonempty α] [NeZero d] in
lemma expand_noise (Y : Pair α d) (hy : ptrS Y = 0) :
    ∑ a, ∑ b, auxHom α (Fin d) (ent Y a b) * siteHom α (Fin d) (spin a b) = Y := by
  have h := congrArg residual (expand_pair Y)
  simp only [residual_sum,residual_simple] at h
  exact h.trans (by rw [residual,hy,map_zero,sub_zero])

def relax (z : ℂ) : ℂ := ((1-‖z‖^2:ℝ):ℂ)

def pulse (n : ℕ) (z : ℂ) (q : Mat (Fin d)) :=
  ∑ l : Fin n, (z * relax z^(n-1-l.val)) • loc l q

omit [NeZero d] in
lemma pulse_zero (z : ℂ) (q : Mat (Fin d)) : pulse 0 z q = 0 := by
  simp [pulse]

lemma pulse_succ (z : ℂ) (n : ℕ) (q : Mat (Fin d)) :
    pulse (n+1) z q = relax z • Finite.padR 1 (pulse n z q) +
      z • loc (Fin.last n) q := by
  rw [pulse,Fin.sum_univ_castSucc,pulse,map_sum,Finset.smul_sum]
  simp only [Fin.val_last,Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [Fin.val_castSucc,show n-l.val=n-1-l.val+1 by omega,pow_succ,
    map_smul,Finite.padR_loc,smul_smul,mul_comm (relax z) _,mul_assoc]
  rfl

def drive (Y : Pair α d) (n : ℕ) (z : ℂ) : Mat (α × Cfg d n) :=
  ∑ a, ∑ b, auxHom α _ (ent Y a b) * siteHom α _ (pulse n z (spin a b))

omit [Nonempty α] [NeZero d] in
lemma drive_zero (Y : Pair α d) (z : ℂ) : drive Y 0 z = 0 := by
  simp only [drive,pulse_zero,map_zero,mul_zero,sum_const_zero]

omit [Nonempty α] in
lemma drive_succ (Y : Pair α d) (hy : ptrS Y = 0) (n : ℕ) (z : ℂ) :
    drive Y (n+1) z = relax z • xE α 1 (drive Y n z) + z • thA (Fin.last n) Y := by
  have h := congrArg (thA (Fin.last n)) (expand_noise Y hy)
  simp only [map_sum,map_mul,thA_aux,thA_site] at h
  rw [← h]
  simp only [drive,pulse_succ,map_add,map_smul,Matrix.mul_add,Matrix.mul_smul,
    map_sum,map_mul,xE_aux,xE_site,Finset.smul_sum,sum_add_distrib]


end Kpz.Fluctuation

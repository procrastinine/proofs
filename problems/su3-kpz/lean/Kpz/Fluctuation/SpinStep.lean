import Kpz.Fluctuation.Attach
import Kpz.ThermalTransport.SweepBlock

/-!
# The spin at the end of a finite row

The register sweep is a matrix algebra embedding. When a site is
appended, the new interaction uses the image of the register under
this embedding.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]

open Kpz.Profile Kpz.Profile.Scatter Kpz.ThermalTransport.Auxiliary

def sweepHom (G : Gate α d) (n : ℕ) : Mat α →ₐ[ℂ] Mat (α × Cfg d n) where
  toFun X := registerSweep G X n
  map_zero' := by rw [registerSweep,map_zero,Matrix.mul_zero,Matrix.zero_mul]
  map_one' := by rw [registerSweep,map_one,Matrix.mul_one,G.Ug_unitary.1]
  map_add' X Y := by
    simp only [registerSweep,map_add,Matrix.mul_add,Matrix.add_mul]
  map_mul' X Y := by
    rw [registerSweep,registerSweep,registerSweep,map_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G.Ug G.Ugᴴ,G.Ug_unitary.2,one_mul]
  commutes' c := by
    rw [registerSweep,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      map_smul,map_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,G.Ug_unitary.1]

omit [Nonempty α] [NeZero d] in
lemma sweepHom_apply (G : Gate α d) (n : ℕ) (X : Mat α) :
    sweepHom G n X = G.Ugᴴ * auxHom α (Cfg d n) X * G.Ug := rfl

omit [Nonempty α] [NeZero d] in
lemma sweepHom_adj (G : Gate α d) (n : ℕ) (X : Mat α) :
    (sweepHom G n X)ᴴ = sweepHom G n Xᴴ := by
  rw [sweepHom_apply,sweepHom_apply,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_auxHom,conjTranspose_conjTranspose,mul_assoc]

omit [Nonempty α] [NeZero d] in
lemma extend_sweep (G : Gate α d) (n : ℕ) (X : Pair α d) :
    Cut.extend (Fin d) (sweepHom G n) X =
      auxHom _ (Fin d) (G.Ug (r:=n))ᴴ *
      Cut.extend (Fin d) (auxHom α (Cfg d n)) X *
      auxHom _ (Fin d) G.Ug := by
  apply ext_ent
  intro i j
  rw [ent_mul, sum_eq_single j (fun k _ h => by
    rw [ent_aux,ite_eq_right h,Matrix.mul_zero]) (by simp),ent_aux,ite_eq_left rfl,
    ent_mul,sum_eq_single i (fun k _ h => by rw [ent_aux,ite_eq_right h.symm,Matrix.zero_mul])
      (by simp),ent_aux,ite_eq_left rfl]
  rfl

omit [Nonempty α] in
lemma sweep_extra (G : Gate α d) (n : ℕ) (X : Mat α) :
    sweepHom G (n+1) X = attach α d n (Cut.extend (Fin d) (sweepHom G n)
      (G.Rᴴ * auxHom α (Fin d) X * G.R)) := by
  rw [sweepHom_apply,extend_sweep,map_mul,map_mul,attach_old,attach_old,attach_new,
    ← conjTranspose_xE,← G.Uk_eq_Ug,G.Uk_succ (Nat.lt_succ_self n),← G.Uk_eq_Ug,G.xE_Uk _ le_rfl,
    map_mul,map_mul,thA_conjTranspose,thA_aux,conjTranspose_mul,Gate.Rg]
  simp only [Matrix.mul_assoc]
  rfl

variable {G : Gate α d} {X : Colours α d} {z : ℂ}

omit [Nonempty α] in
theorem Carries.step (h : Carries G X z) (n : ℕ) (i j : Fin d) :
    sweepHom G (n+1) (X i j) = attach α d n
      (update (spectatorGate (sweepHom G n) (sweepHom_adj G n) G)
        (placed (sweepHom G n) X) i j) := by
  rw [sweep_extra,← (h.place _ (sweepHom_adj G n)).conjugate,map_mul (Cut.extend _ _),map_mul (Cut.extend _ _),
    Cut.extend_auxHom,← Cut.extend_adj _ (sweepHom_adj G n)]
  rfl

end Kpz.Fluctuation

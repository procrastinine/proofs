import Kpz.ThermalState.MarkInvariant

/-!
# Finite partial traces in normalized-trace convention

Representing a linear measurement by its unique trace-dual matrix
lets us restrict a state to any subinterval. Positivity, normalization
and operator tests then pass to the smaller interval.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

variable {o : ℕ}

/-- The matrix representing a complex linear functional via normalized trace. -/
def dualMatrix (F : Obs d n →ₗ[ℂ] ℂ) : Obs d n :=
  (Fintype.card (Cfg d n) : ℂ) • Matrix.of fun i j => F (Matrix.single j i 1)

theorem dualMatrix_eval (F : Obs d n →ₗ[ℂ] ℂ) (X : Obs d n) :
    ntr (X * dualMatrix F) = F X := by
  have hc : (Fintype.card (Cfg d n):ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs (i j : Cfg d n) (z : ℂ) :
      ntr (Matrix.single i j z * dualMatrix F) = F (Matrix.single i j z) := by
    rw [dualMatrix, Matrix.mul_smul, ntr_smul, ntr, mul_inv_cancel_left₀ hc,
      Matrix.trace_single_mul, Matrix.of_apply, ← map_smul, Matrix.smul_single,
      smul_eq_mul, mul_one]
  rw [Matrix.matrix_eq_sum_single X]
  simp only [Finset.sum_mul, ntr_sum, map_sum, hs]

/-- Restriction of a density to a matrix algebra of a subinterval. -/
def restrictionForm (o n : ℕ) (P : Obs d m) : Obs d n →ₗ[ℂ] ℂ where
  toFun A := ntr (P * padL d 0 m o n A)
  map_add' A B := by rw [map_add, Matrix.mul_add, ntr_add]
  map_smul' z A := by rw [map_smul, Matrix.mul_smul, ntr_smul, RingHom.id_apply, smul_eq_mul]

theorem dual_restrict (o n : ℕ) (P : Obs d m) (A : Obs d n) :
    ntr (dualMatrix (restrictionForm o n P) * A) = ntr (P * padL d 0 m o n A) := by
  rw [ntr_mul_comm, dualMatrix_eval]; rfl

/-- Partial trace to n sites, starting at offset o. -/
def marginal (o n : ℕ) : Obs d m →ₗ[ℂ] Obs d n where
  toFun P := dualMatrix (restrictionForm o n P)
  map_add' P Q := by
    apply ext_word
    intro x
    rw [Matrix.add_mul, ntr_add, dual_restrict, dual_restrict, dual_restrict,
      Matrix.add_mul, ntr_add]
  map_smul' z P := by
    apply ext_word
    intro x
    rw [RingHom.id_apply, Matrix.smul_mul, ntr_smul, dual_restrict, dual_restrict,
      Matrix.smul_mul, ntr_smul]

theorem marginal_eval (P : Obs d m) (o : ℕ) (A : Obs d n) :
    ntr (marginal o n P * A) = ntr (P * padL d 0 m o n A) :=
  dual_restrict o n P A

theorem marginal_measure (P : Obs d m) (o : ℕ) (F : Obs d n →ₗ[ℂ] ℂ) :
    F (marginal o n P) = ntr (P * padL d 0 m o n (dualMatrix F)) := by
  rw [← dualMatrix_eval F, marginal_eval]

theorem marginal_trace (P : Obs d m) (h : o+n ≤ m) : ntr (marginal o n P) = ntr P := by
  have he := marginal_eval P o (1 : Obs d n)
  rwa [Matrix.mul_one, pad_identity h, Matrix.mul_one] at he

theorem marginal_normalized {P : Obs d m} (hp : ntr P = 1) (h : o+n ≤ m) :
    ntr (marginal o n P) = 1 := (marginal_trace P h).trans hp

theorem marginal_herm {P : Obs d m} (hp : Pᴴ = P) (h : o+n ≤ m) :
    (marginal o n P)ᴴ = marginal o n P := by
  have ht (k : ℕ) (A : Obs d k) : ntr Aᴴ = star (ntr A) := by
    rw [ntr, trace_conjTranspose, ntr, star_mul', star_inv₀, star_natCast]
  apply ext_word
  intro x
  rw [← conjTranspose_conjTranspose (word x 0 n), ← conjTranspose_mul, ht,
    ntr_mul_comm, marginal_eval, ← ht, conjTranspose_mul, pad_adjoint h, hp,
    ntr_mul_comm, marginal_eval, conjTranspose_conjTranspose, conjTranspose_conjTranspose]

theorem marginal_nonnegative {P : Obs d m} (hp : 0 ≤ P) (h : o+n ≤ m) :
    0 ≤ marginal o n P := by
  rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨marginal_herm (IsSelfAdjoint.of_nonneg hp) h, fun x => ?_⟩
  have hu : 0 ≤ vecMulVec x (star x) :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_vecMulVec_self_star x)
  have he := nonneg_ntr_product hp (pad_nonnegative h hu)
  rw [← marginal_eval, ntr, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at he
  have hc : (Fintype.card (Cfg d n):ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh := mul_nonneg (show 0 ≤ (Fintype.card (Cfg d n):ℂ) by positivity) he
  rwa [mul_inv_cancel_left₀ hc] at hh

end Kpz.ThermalState.Block

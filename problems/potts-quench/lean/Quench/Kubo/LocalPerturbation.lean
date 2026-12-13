module

public import Quench.Kubo.LightCone
public import Quench.Kubo.MassTrace

/-!
# Transferring real moment bounds through an operator-norm error
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo.Locality

open Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  {X Y D M : Matrix I I ℂ} {A B : ℝ}

local notation "Op" => Matrix I I ℂ


open Protocol
local notation "V" => EuclideanSpace ℂ I

omit [Nonempty I] in
theorem hermitian_factor (hD : D.IsHermitian) (hA : ‖D‖ ≤ A) :
    TraceBound (toEuclideanLin D) 0 A := by
  have h := Matrix.isSymmetric_toEuclideanLin_iff.mpr hD
  let e := h.eigenvectorBasis rfl
  let d := h.eigenvalues rfl
  rcases ((norm_nonneg _).trans hA).eq_or_lt with ha|ha
  · have he : D = 0 := norm_le_zero_iff.mp (hA.trans_eq ha.symm)
    rw [he,map_zero,← ha]
    simpa using (TraceBound.one (H := V)).smul 0
  have hd (j : EigenIndex V) : ‖(d j : ℂ)‖ ≤ A := by
    have hh : toEuclideanCLM (𝕜 := ℂ) D (e j) = (d j:ℂ) • e j :=
      h.apply_eigenvectorBasis rfl j
    have he := (toEuclideanCLM (𝕜 := ℂ) D).le_opNorm (e j)
    rw [hh,norm_smul,e.norm_eq_one,mul_one,mul_one,l2_opNorm_toEuclideanCLM] at he
    exact he.trans hA
  let P : PowerFactor V := {
    basis := e
    weight := fun _ => ((Fintype.card (EigenIndex V):ℝ)+1)⁻¹
    unit := fun j => d j / (A:ℂ)
    nonnegative := fun _ => by positivity
    mass := by
      rw [sum_const,card_univ,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      linarith
    bound := fun j => by
      rw [norm_div,Complex.norm_real A,Real.norm_of_nonneg ha.le,div_le_iff₀ ha,one_mul]
      exact hd j }
  have hp : toEuclideanLin D = (A:ℂ) • P.op 0 := by
    apply e.toBasis.ext
    intro j
    change toEuclideanLin D (e j) = (A:ℂ) • P.op 0 (P.basis j)
    rw [PowerFactor.op,spectralMap_basis,smul_smul]
    have hu : (A:ℂ) * P.coeff 0 j = (d j:ℂ) := by
      have hm : (0:ℝ) < ((Fintype.card (EigenIndex V):ℝ)+1)⁻¹ := by positivity
      simp only [PowerFactor.coeff,P,hm.ne',ite_false,mul_zero,Complex.exp_zero,mul_one]
      exact mul_div_cancel₀ _ (by exact_mod_cast ha.ne')
    rw [hu]
    exact h.apply_eigenvectorBasis rfl j
  have hh := (TraceBound.factor P (z := 0) (by simp)).smul (A:ℂ)
  rw [← hp,Complex.zero_re,Complex.norm_real,Real.norm_of_nonneg ha.le,mul_one] at hh
  exact hh

theorem tilt_norm (hX : X.IsHermitian) (hD : D.IsHermitian) (hA : ‖D‖ ≤ A)
    {s : ℝ} :
    BoundedTilt (Real.exp (s*A) * massTrace X) X D s := by
  refine ⟨hD,fun t ht => ⟨hX.add (hD.smul (by rfl)),?_⟩⟩
  have hd := zero_factor_smul (hermitian_factor hD hA) t
  exact (partition_growth hX (hD.smul (by rfl)) hd).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ht ((norm_nonneg _).trans hA))) (massTrace_pos hX).le)

theorem tilt_error {R : ℝ} (hd : BoundedTilt B X D R)
    (hM : M.IsHermitian) (hA : ‖M-D‖ ≤ A) :
    BoundedTilt (Real.exp (R*A) * B) X M R := by
  refine ⟨hM,fun t ht => ?_⟩
  have he := hd.2 t ht
  have hh := zero_factor_smul (hermitian_factor (hM.sub hd.1) hA) t
  have hp := partition_growth he.1 ((hM.sub hd.1).smul (by rfl)) hh
  have hsum : X + t • D + t • (M-D) = X + t • M := by rw [smul_sub]; abel
  rw [← hsum]
  refine ⟨he.1.add ((hM.sub hd.1).smul (by rfl)),hp.trans ?_⟩
  exact mul_le_mul (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ht ((norm_nonneg _).trans hA))) he.2
    (massTrace_pos he.1).le (Real.exp_pos _).le

theorem expectation_error (hX : X.IsHermitian) (hD : D.IsHermitian)
    (hM : M.IsHermitian) (hA : ‖D-M‖ ≤ A) :
    ‖trace (D * exp X) / ((massTrace X : ℝ):ℂ) -
      trace (M * exp X) / ((massTrace X : ℝ):ℂ)‖ ≤ A := by
  have hp := massTrace_pos hX
  rw [← sub_div,← trace_sub,← sub_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,
    div_le_iff₀ hp]
  exact mark_partition hX (hermitian_factor (hD.sub hM) hA)

end Quench.Potts.Kubo.Locality
end

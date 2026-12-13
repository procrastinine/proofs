module

public import Mbl.Localization.Contraction

/-!
# Four-point correlations and occupation covariance

Anticommuting one projected creation operator through three factors
gives the four-point Wick formula in a filled state. For orthogonal
wave functions the connected occupation correlation is nonpositive
and equals minus a square. The result holds in every finite matrix
representation of the canonical anticommutation relations.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix Mbl.Memory.Ising Mbl.Probability
open scoped Matrix.Norms.L2Operator

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Connected correlation, keeping the order of the two observables. -/
def connected (w : K → ℂ) (A B : Matrix K K ℂ) : ℂ :=
  elem w (A * B) w - elem w A w * elem w B w

namespace CAR

variable {I : Type*} [Fintype I] [DecidableEq I]
    {F : CAR I (Matrix K K ℂ)} {x : Bits I} {w : K → ℂ}

lemma Filled.hole (h : F.Filled x w) (v r : I → ℝ) :
    elem w (F.wave v * star (F.wave r)) w = (r ⬝ᵥ v : ℝ) - (kernel x r v : ℂ) := by
  rw [← h.two_point, eq_sub_of_add_eq (F.waves_mixed v r), elem, sub_mulVec,
    smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, h.unit, Complex.real_smul,
    mul_one, elem]

lemma Filled.contract_three (h : F.Filled x w) (u v r s : I → ℝ) :
    (star (F.wave (occupied x u)) * F.wave v * (star (F.wave r) * F.wave s)) *ᵥ w =
      kernel x u v • ((star (F.wave r) * F.wave s) *ᵥ w) +
      kernel x u s • ((F.wave v * star (F.wave r)) *ᵥ w) := by
  have he : F.wave v * star (F.wave (occupied x u)) * (star (F.wave r) * F.wave s) =
      -((F.wave v * star (F.wave r)) * (star (F.wave (occupied x u)) * F.wave s)) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (star (F.wave (occupied x u))),
      F.creators_anti, neg_mul, mul_neg]
    simp only [Matrix.mul_assoc]
  rw [eq_sub_of_add_eq' (F.waves_mixed v (occupied x u)), sub_mul, smul_mul_assoc,
    one_mul, he, sub_neg_eq_add, add_mulVec, smul_mulVec,
    ← mulVec_mulVec w (F.wave v * star (F.wave r)), h.contract, mulVec_smul]
  rfl

/-- Wick's formula for four alternating real wave functions. -/
theorem Filled.four_point (h : F.Filled x w) (u v r s : I → ℝ) :
    elem w (star (F.wave u) * F.wave v * (star (F.wave r) * F.wave s)) w =
      (kernel x u v : ℂ) * (kernel x r s : ℂ) +
      (kernel x u s : ℂ) * ((r ⬝ᵥ v : ℝ) - (kernel x r v : ℂ)) := by
  rw [Matrix.mul_assoc (star (F.wave u)), h.project_left, ← Matrix.mul_assoc,
    ← h.two_point r s, ← h.hole v r, elem, h.contract_three, dotProduct_add,
    dotProduct_smul, dotProduct_smul, Complex.real_smul, Complex.real_smul]
  rfl

/-- The occupation covariance of orthogonal orbitals is a negative square. -/
theorem Filled.covariance (h : F.Filled x w) (u v : I → ℝ) (huv : v ⬝ᵥ u = 0) :
    connected w (occupation (F.wave u)) (occupation (F.wave v)) =
      -((kernel x u v : ℂ) ^ 2) := by
  rw [connected, occupation, occupation, h.four_point, h.two_point, h.two_point,
    huv, Complex.ofReal_zero, kernel_comm x v u]
  ring

lemma charge_expand (a b : Matrix K K ℂ) :
    charge a * charge b =
      (occupation a * occupation b + occupation a * occupation b) +
      (occupation a * occupation b + occupation a * occupation b) -
      (occupation a + occupation a) - (occupation b + occupation b) + 1 := by
  unfold charge
  noncomm_ring

lemma connected_charge (hw : star w ⬝ᵥ w = 1) (a b : Matrix K K ℂ) :
    connected w (charge a) (charge b) = 4 * connected w (occupation a) (occupation b) := by
  rw [connected, charge_expand, connected]
  simp only [charge, elem, add_mulVec, sub_mulVec, one_mulVec, dotProduct_add,
    dotProduct_sub, hw]
  ring

end CAR

end Mbl.Localization

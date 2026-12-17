import Kpz.ThermalCurrent.VertexQuadraticSize
import Kpz.ThermalCurrent.VertexContract
import Kpz.Yangian.RootIdentity

/-!
# Two scaled generators and their local commutators

For false use T divided by s and for true use J divided by s².
Each matrix is recovered from the corresponding scaled coupling by a
physical trace. Commuting a coupling with a generator gives a linear
or cubic polynomial on the physical tensor product.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder


def letter (i : Bool) (a : Fin N) : Mat α :=
  if i then ((s:ℂ)^2)⁻¹ • P.J a else (s:ℂ)⁻¹ • P.T a

def scaled (i : Bool) : PairM α (Fin d) :=
  if i then ((s:ℂ)^2)⁻¹ • P.Y else (s:ℂ)⁻¹ • P.W

def even := ((s:ℂ)^2)⁻¹ • P.C

lemma even_eq : P.even = ((s:ℂ)^2)⁻¹ • ((c s h:ℂ) • 1) -
    (1/2:ℂ) • (P.scaled false * P.scaled false) := by
  simp only [even,C,scaled,Bool.false_eq_true,ite_false,Matrix.smul_mul,Matrix.mul_smul,
    sq]
  module

lemma YT (a : Fin N) : adM P.Y (P.T a ⊗ₖ 1) = adM (siteR V a) P.Y := by
  have he := (P.Y_total a).eq
  simp only [ad_apply,Matrix.mul_add,Matrix.add_mul] at he ⊢
  linear_combination (norm := module) he

/-- The only cubic case occurs for two scaled J generators.
All other pairs are closed under the linear Lie action. -/
theorem scaled_action (i j : Bool) (a : Fin N) :
    (s:ℂ) • adM (P.scaled i) (auxHom α _ (P.letter j a)) =
      if i && j then
        (-(1/2):ℂ) • (P.even * adM (siteR V a) (P.scaled false) +
          adM (siteR V a) (P.scaled false) * P.even)
      else adM (siteR V a) (P.scaled (i || j)) := by
  have h₁ : ∀ X : PairM α (Fin d), (s:ℂ) • (s:ℂ)⁻¹ • (s:ℂ)⁻¹ • X = (s:ℂ)⁻¹ • X := by
    intro X
    by_cases hs : (s:ℂ) = 0
    · simp [hs]
    rw [smul_smul,mul_inv_cancel₀ hs,one_smul]
  have h₂ : ∀ X : PairM α (Fin d), (s:ℂ) • ((s:ℂ)^2)⁻¹ • (s:ℂ)⁻¹ • X =
      ((s:ℂ)^2)⁻¹ • X := by
    intro X
    rw [smul_comm,smul_smul (s:ℂ) (s:ℂ)⁻¹]
    by_cases hs : (s:ℂ) = 0
    · simp [hs]
    rw [mul_inv_cancel₀ hs,one_smul]
  have h₃ : ∀ X : PairM α (Fin d), (s:ℂ) • ((s:ℂ)^2)⁻¹ • ((s:ℂ)^2)⁻¹ • X =
      ((s:ℂ)^2)⁻¹ • (s:ℂ)⁻¹ • X := by
    intro X
    rw [show ((s:ℂ)^2)⁻¹ • X = (s:ℂ)⁻¹ • (s:ℂ)⁻¹ • X by rw [smul_smul,← sq,inv_pow],h₂]
  cases i <;> cases j
  · simp only [scaled,letter,Bool.false_eq_true,ite_false,Bool.false_and,Bool.false_or,
      map_smul,ad_smul_left,h₁,auxHom_apply,← P.D_site,D]
  · simp only [scaled,letter,Bool.false_eq_true,ite_false,Bool.false_and,Bool.false_or,
      ite_true,map_smul,ad_smul_left,auxHom_apply]
    rw [h₂,P.WJ,P.YT]
  · simp only [scaled,letter,Bool.false_eq_true,ite_false,Bool.true_and,Bool.true_or,
      ite_true,map_smul,ad_smul_left,auxHom_apply,P.YT]
    rw [smul_comm (s:ℂ)⁻¹,h₂]
  simp only [scaled,letter,Bool.false_eq_true,ite_false,Bool.true_and,
    ite_true,map_smul,ad_smul_left,h₃,auxHom_apply,P.cubic,P.D_site,even,
    Matrix.smul_mul,Matrix.mul_smul]
  module

theorem contract_coupling (U : Fin N → Mat α) (a : Fin N) :
    contract (V.T a) (coupling V U) = (V.cT:ℂ) • U a := by
  rw [coupling,map_sum]
  simp only [contract_eq,siteHom_apply,← mul_kronecker_mul,one_mul,trR_kron,
    V.trace_orth,ite_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]

theorem read_scaled (i : Bool) (a : Fin N) :
    contract (V.T a) (P.scaled i) = (V.cT:ℂ) • P.letter i a := by
  cases i
  · have he : contract (V.T a) (1 : PairM α (Fin d)) = 0 := by
      rw [← map_one (auxHom α (Fin d)),contract_aux,V.ntr_T,zero_smul]
    simp only [scaled,letter,Bool.false_eq_true,ite_false,W,shift,map_smul,map_add,
      contract_coupling,he,smul_zero,add_zero]
    exact smul_comm _ _ _
  simp only [scaled,letter,ite_true,Y,map_smul,contract_coupling]
  exact smul_comm _ _ _

theorem read_ad (Z : Mat α) (a : Fin N) (X : PairM α (Fin d)) :
    contract (V.T a) (adM (auxHom α _ Z) X) = adM Z (contract (V.T a) X) := by
  rw [ad_apply,map_sub,contract_left,contract_right,ad_apply]

variable [NeZero d]

theorem read_norm (a : Fin N) (X : PairM α (Fin d)) :
    ‖contract (V.T a) X‖ ≤ ‖V.T‖ * ‖X‖ := by
  have he := contract_norm (show (0 : Mat (Fin d)) ≤ 1 from zero_le_one)
    ntr_one (siteHom α (Fin d) (V.T a) * X)
  rw [contract_eq,map_one,one_mul] at he
  exact he.trans ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_siteHom _ _).trans (norm_le_pi_norm _ _)) (norm_nonneg _)))

end Quadratic
end Kpz.ThermalCurrent

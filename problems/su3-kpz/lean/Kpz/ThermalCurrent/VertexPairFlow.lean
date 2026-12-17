import Kpz.ThermalCurrent.VertexPairTrace
import Kpz.ThermalCurrent.SparseRotation
import Kpz.ThermalCurrent.VertexFamily

/-!
# Uniform bounds on the generator of a pair rotation

The norm of the scaled coupling controls its individual coefficients
by the one-site trace identity. The Lie bracket then gives an inverse
power of the scale every time two coefficients are commuted.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {R : Gate α d} {E S U : Finset (Fin n)} {i : Fin n}
    {X : Obs d n} {Y : Joint α d n}

variable {σ B : ℝ}

def flowCoeff (A : Rep G α) (σ : ℝ) (a : Fin N) :=
  ((Real.pi:ℂ) * Complex.I * (σ:ℂ)⁻¹) • A.T a

def pairFlowCost (V : Rep G (Fin d)) (B : ℝ) :=
  Real.pi^2 * Turn.chargeCost G * liftCost V * B

theorem pairFlowCost_nonneg (V : Rep G (Fin d)) (hB : 0 ≤ B) :
    0 ≤ pairFlowCost V B := by
  have hc := Turn.chargeCost_nonneg G
  have hv := liftCost_nonneg V
  unfold pairFlowCost
  positivity

theorem pair_flow (A : Rep G α) (V : Rep G (Fin d)) (σ : ℝ) :
    LocalForm V (flowCoeff A σ) 0 (((Real.pi:ℂ) * Complex.I) • scaledPair A V σ) := by
  unfold LocalForm
  simp only [scaledPair,pairX,smul_smul,Finset.smul_sum,flowCoeff,map_smul,
    smul_mul_assoc,auxHom_apply,siteHom_apply,← mul_kronecker_mul,Matrix.mul_one,
    Matrix.one_mul,zero_smul,add_zero]

theorem pair_flow_skew (A : Rep G α) (V : Rep G (Fin d)) (σ : ℝ) :
    (((Real.pi:ℂ) * Complex.I) • scaledPair A V σ)ᴴ =
      -(((Real.pi:ℂ) * Complex.I) • scaledPair A V σ) := by
  rw [conjTranspose_smul,scaledPair_herm,Complex.star_def,map_mul,Complex.conj_I,
    Complex.conj_ofReal,mul_neg,neg_smul]

variable [NeZero d]

theorem spin_le_scaled (hv : V.cT ≠ 0) (hσ : 0 < σ)
    (hb : ‖scaledPair A V σ‖ ≤ B) (a : Fin N) :
    ‖A.T a‖ ≤ σ * (liftCost V * B) := by
  have h := scaledSpin hv hb a
  rw [norm_smul,norm_inv,Complex.norm_of_nonneg hσ.le,inv_mul_le_iff₀ hσ] at h
  exact h

theorem spin_comm_scaled (hv : V.cT ≠ 0) (hσ : 0 < σ)
    (hb : ‖scaledPair A V σ‖ ≤ B) (a b : Fin N) :
    ‖adM (A.T a) (A.T b)‖ ≤ Turn.chargeCost G * (σ * (liftCost V * B)) := by
  have hB := (norm_nonneg _).trans hb
  have hl := liftCost_nonneg V
  rw [ad_apply,A.comm,norm_smul,Complex.norm_I,one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Turn.pairCost_le G a b) (by positivity))
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun c _ => ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (spin_le_scaled hv hσ hb c) (abs_nonneg _)

theorem flowCoeff_comm (hv : V.cT ≠ 0) (hσ : 0 < σ)
    (hb : ‖scaledPair A V σ‖ ≤ B) (a b : Fin N) :
    ‖adM (flowCoeff A σ a) (flowCoeff A σ b)‖ ≤ pairFlowCost V B / σ := by
  rw [flowCoeff,flowCoeff,ad_apply,smul_mul_smul_comm,smul_mul_smul_comm,
    ← smul_sub,norm_smul,← sq,norm_pow,norm_mul,norm_mul,Complex.norm_I,mul_one,
    norm_inv,Complex.norm_of_nonneg hσ.le,Complex.norm_of_nonneg Real.pi_pos.le]
  refine (mul_le_mul_of_nonneg_left (spin_comm_scaled hv hσ hb a b) (sq_nonneg _)).trans_eq ?_
  unfold pairFlowCost
  field_simp

end Sparse
end Kpz.ThermalCurrent

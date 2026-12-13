import Kpz.Profile.WaveExchangeFormula
import Kpz.Profile.WaveExchangeContent
import Kpz.Profile.ScatterNearExchange
import Kpz.Profile.ScatterPairCrossing
import Kpz.Profile.ScatterMiddleHS
import Kpz.Profile.ScatterBlockNorm

/-!
# A normalized exchange fluctuation estimate independent of the width
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


open Kpz.Rows.Gate
open scoped MatrixOrder ComplexOrder

lemma inverse_variance {C P : Matrix ι ι ℂ} {m b : ℝ}
    (hc : C.IsHermitian) (hp : P.PosDef) (hi : C * P = 1)
    (hm : tauA C = (m:ℂ)) (hb : tauA P = (b:ℂ)) :
    normalizedHS (centeredExchange C)^2 ≤ ‖C‖ * (m * (m*b-1)) := by
  let B := CFC.sqrt P
  have hB : Bᴴ = B := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)
  have hP : B * B = P := CFC.sqrt_mul_sqrt_self P (Matrix.nonneg_iff_posSemidef.mpr hp.posSemidef)
  have h₁ : ‖C * B‖ ^ 2 = ‖C‖ := by
    have he := CStarRing.norm_self_mul_star (x := C*B)
    rw [Matrix.star_eq_conjTranspose,conjTranspose_mul,hB,hc.eq,← Matrix.mul_assoc,
      Matrix.mul_assoc C B B,hP,hi,Matrix.one_mul] at he
    exact (sq _).trans he.symm
  let Z := C - (m:ℂ) • 1
  have hz : Zᴴ = Z := by
    simp only [Z, conjTranspose_sub,hc.eq,conjTranspose_smul,Complex.star_def,
      Complex.conj_ofReal,conjTranspose_one]
  have h₂ : normalizedHS (B*Z)^2 = m*(m*b-1) := by
    have he : Z*P = 1 - (m:ℂ) • P := by rw [show Z = _ from rfl,
      Matrix.sub_mul,hi,Matrix.smul_mul, Matrix.one_mul]
    have ht : tauA (Z * P * Z) = ((m*(m*b-1):ℝ):ℂ) := by
      rw [he,Matrix.sub_mul,Matrix.one_mul, Matrix.smul_mul]
      unfold Z
      rw [Matrix.mul_sub,mul_eq_one_comm.mp hi, Matrix.mul_smul,Matrix.mul_one,
        tauA_sub,tauA_sub,tauA_smul,tauA_smul,tauA_sub,tauA_smul,tauA_one,hm,hb]
      push_cast
      ring
    rw [normalizedHS_sq,conjTranspose_mul,hB,hz,← Matrix.mul_assoc,Matrix.mul_assoc Z B B,hP,
      ht,Complex.ofReal_re]
  have h₃ := hs_mul_left (C*B) (B*Z)
  rw [← Matrix.mul_assoc,Matrix.mul_assoc C B B,hP,hi,Matrix.one_mul] at h₃
  rw [centeredExchange,hm]
  exact (pow_le_pow_left₀ (normalizedHS_nonneg _) h₃ 2).trans_eq
    (by rw [mul_pow,h₁,h₂])

namespace Cells

def mean (s a b : ℕ) (x : ℝ) := block s a b x * block s a 0 0 /
  (block s a 0 x * block s a b 0)

lemma mean_pos (s a b : ℕ) {x : ℝ} (hx : |x| < 1) : 0 < mean s a b x :=
  div_pos (mul_pos (positive _ _ _ hx) (positive _ _ _ (by simp)))
    (mul_pos (positive _ _ _ hx) (positive _ _ _ (by simp)))

lemma pair_error (s a b : ℕ) {x : ℝ} (hx : |x| < 1) (hh : x^2 * weight s a ≤ 1/16) :
    mean s a b x * mean s a b (-x) - 1 ≤ 9/8 * x^2 * weight s a := by
  have hb : mean s a b x * mean s a b (-x) = pairRatio s a b x / pairRatio s a 0 x := by
    simp only [mean,pairRatio,div_eq_mul_inv,mul_inv,inv_inv]
    ring
  rw [hb]
  have hv := pair_lower s a hx
  have hw := weight_pos s a
  have ht := pair_upper s a b hx
  rw [sub_le_iff_le_add,div_le_iff₀ (by linarith : 0 < pairRatio s a 0 x)]
  refine ht.trans ?_
  have h₀ : 0 ≤ x^2 * weight s a := by positivity
  have h := mul_le_mul_of_nonneg_left hv (show 0 ≤ 9/8*x^2*weight s a+1 by positivity)
  refine le_trans ?_ h
  nlinarith only [h₀,mul_nonneg h₀ (sub_nonneg.mpr hh)]

end Cells


end Kpz.Profile.Scatter

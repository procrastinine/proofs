module

public import Quench.Thermal.OffsetCriterion
public import Mathlib.Analysis.Analytic.Binomial

/-!
# The positive chiral binomial series

The coefficients are the same gamma ratios as in the two-offset
exclusion theorem, here normalized to have constant term one.
For a real separation only the squared modulus of one chiral
series is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

open Complex
open scoped ComplexConjugate

def chiralCoeff (x : ℝ) (i : ℕ) := Tower.R x 1 i / Real.Gamma x

def chiralTerm (x : ℝ) (z : ℂ) (i : ℕ) := (chiralCoeff x i:ℂ) * z ^ i

variable {x : ℝ} {z : ℂ}

theorem chiralCoeff_pos (hx : 0 < x) (i : ℕ) : 0 < chiralCoeff x i :=
  div_pos (Tower.R_pos hx zero_lt_one _) (Real.Gamma_pos_of_pos hx)

theorem chiralCoeff_zero (hx : 0 < x) : chiralCoeff x 0 = 1 := by
  simp [chiralCoeff,Tower.R,Tower.G,(Real.Gamma_pos_of_pos hx).ne']

theorem chiralCoeff_rec (hx : 0 < x) (i : ℕ) :
    ((i:ℝ)+1) * chiralCoeff x (i+1) = chiralCoeff x i * (x+i) := by
  rw [chiralCoeff,chiralCoeff,Tower.R_succ hx zero_lt_one]
  field_simp
  ring

theorem chiralCoeff_eq (hx : 0 < x) (i : ℕ) :
    (chiralCoeff x i:ℂ) = Ring.multichoose (x:ℂ) i := by
  induction i with
  | zero => rw [chiralCoeff_zero hx,ofReal_one,Ring.multichoose_zero_right]
  | succ i ih =>
    apply mul_left_cancel₀ (show ((i+1).factorial:ℂ) ≠ 0 from
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    conv_rhs => rw [← nsmul_eq_mul]
    rw [Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      ascPochhammer_succ_right,Polynomial.smeval_mul,
      ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer,← ih,nsmul_eq_mul,
      Polynomial.smeval_add,Polynomial.smeval_X,Polynomial.smeval_natCast,pow_zero,
      nsmul_eq_mul,mul_one,Nat.factorial_succ]
    have he := congrArg Complex.ofReal (chiralCoeff_rec hx i)
    push_cast at he ⊢
    linear_combination (↑i.factorial:ℂ) * he

theorem chiral_sum (hx : 0 < x) (hz : ‖z‖ < 1) :
    HasSum (chiralTerm x z) (1 / (1-z)^(x:ℂ)) := by
  have hm : z ∈ Metric.eball (0:ℂ) 1 := by
    rw [← ENNReal.ofReal_one,Metric.eball_ofReal,Metric.mem_ball,dist_zero_right]
    exact hz
  have hh := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero x).hasSum hm
  rw [zero_add] at hh
  refine hh.congr_fun fun i => ?_
  rw [chiralTerm,chiralCoeff_eq hx,Ring.multichoose_eq,
    FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul]

theorem chiral_square (hx : 0 < x) (hz : ‖z‖ < 1) :
    HasSum (fun i : ℕ × ℕ => chiralTerm x z i.1 * conj (chiralTerm x z i.2))
      (↑((‖1-z‖^2) ^ (-x)):ℂ) := by
  have hh := chiral_sum hx hz
  have hc : HasSum (fun i => conj (chiralTerm x z i)) (conj (1 / (1-z)^(x:ℂ))) :=
    hh.map conjCLE conjCLE.continuous
  have hs := hh.mul hc (hh.summable.norm.mul_norm hc.summable.norm).of_norm
  rw [mul_conj,normSq_eq_norm_sq,norm_div,norm_one,norm_cpow_real,one_div,inv_pow,
    ← Real.rpow_mul_natCast (norm_nonneg _) _ 2,mul_comm x,Real.rpow_natCast_mul (norm_nonneg _)] at hs
  rw [Real.rpow_neg (sq_nonneg _)]
  exact hs

end Quench.Thermal
end

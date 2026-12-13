module

public import Mbl.Counting.PowerTaylor
public import Mbl.Counting.BallisticCurrent

/-!
# Detecting the pairing of a distant energy change with the current

The estimate isolates two terms for which spatial separation of the cuts
is needed. The first is the end correction from moving the current in time,
and the second measures failure of factorization across the two cuts.
All other terms are explicit mean-square costs.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {K : Type*} [Fintype K] {M L U J : Matrix K K ℂ}

/-- Failure of product trace across the support of a current. When D,Z
have separated supports and each centered current term misses one of
them, the right-hand side is zero. -/
def splitError (D J Z : Matrix K K ℂ) :=
    ‖tau (D*J*Z) - tau D * tau (J*Z) - tau (D*J) * tau Z‖

lemma density_trace (F : Matrix K K ℂ) : tau (F*star F) = (hsSq F : ℂ) := by
  have h : star (trace (star F*F)) = trace (star F*F) := by
    rw [← trace_conjTranspose,← star_eq_conjTranspose,star_mul,star_star]
  have hi : (trace (star F*F)).im = 0 := by
    have e := congrArg Complex.im h
    rw [Complex.star_def,Complex.conj_im] at e
    linarith
  have he : ((trace (star F*F)).re : ℂ) = trace (star F*F) := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im,hi]
  rw [tau,trace_mul_comm,hsSq,Complex.ofReal_div,Complex.ofReal_natCast,he]

lemma split_lower (F J Z : Matrix K K ℂ) :
    hsSq F * ‖tau (J*Z)‖ ≤ ‖tau (F*star F*J*Z)‖ + splitError (F*star F) J Z +
      ‖tau Z‖ * (Real.sqrt (hsSq F) * Real.sqrt (hsSq (J*F))) := by
  let A := tau (F*star F*J*Z)
  let B := tau (F*star F) * tau (J*Z)
  let C := tau (F*star F*J) * tau Z
  have hC : ‖C‖ ≤ ‖tau Z‖ * (Real.sqrt (hsSq F) * Real.sqrt (hsSq (J*F))) := by
    unfold C
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (current_cost _ _) (norm_nonneg _)
  have hB : ‖B‖ = hsSq F * ‖tau (J*Z)‖ := by
    unfold B
    rw [norm_mul,density_trace,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hsSq_nonneg _)]
  rw [← hB]
  change ‖B‖ ≤ ‖A‖ + ‖A-B-C‖ + _
  have h := norm_sub_norm_le B A
  rw [norm_sub_rev] at h
  linarith [norm_sub_norm_le (A-B) C]

variable [DecidableEq K]

/-- Lower bound on the magnitude of the remote current test per
unit of retained mass. -/
def signal (U M L J : Matrix K K ℂ) (h : ℝ) :=
    |h| * |tracePair J (coords (star U) M-M)| -
      Real.sqrt (hsSq J) * (h^2 * taylorCost M L)

/-- No angular or temporal regularity assumption is needed here. -/
theorem signal_le (hu : U ∈ unitary (Matrix K K ℂ))
    (hm : M.IsHermitian) (hl : L.IsHermitian) (hJ : J.IsHermitian) (h : ℝ) :
    signal U M L J h ≤ ‖tau (J*remote U (propagator M h) (propagator L (-h)))‖ := by
  let A := coords (star U) M-M
  have he : tracePair J A = (tau (J*A)).re := by
    rw [tracePair,hJ.isSelfAdjoint.star_eq,tau,← Complex.ofReal_natCast,Complex.div_ofReal_re]
  have h₁ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (tau (J*A))) (abs_nonneg h)
  rw [← he] at h₁
  have h₂ := norm_sub_norm_le (↑h * Complex.I * tau (J*A))
    (tau (J*remote U (propagator M h) (propagator L (-h))))
  rw [norm_sub_rev] at h₂
  have h₃ := h₂.trans (remote_test hu hm hl h J)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs] at h₃
  change |h| * |tracePair J A| - _ ≤ _
  linarith

/-- The two explicit spatial errors in the finite comparison. -/
def spatialCost (U E Y F G J : Matrix K K ℂ) :=
    ‖boundary U E F G J‖ + splitError (F*star F) J (remote U E Y)

/-- Combining both trace comparisons and the Taylor estimate yields
a pointwise bound with the energy motion on the left. -/
theorem comparison [Nonempty K] (hu : U ∈ unitary (Matrix K K ℂ))
    (hm : M.IsHermitian) (hl : L.IsHermitian) (hJ : J.IsHermitian)
    (h : ℝ) (F G : Matrix K K ℂ) :
    signal U M L J h * hsSq F ≤
      spatialCost U (propagator M h) (propagator L (-h)) F G J +
      Real.sqrt (hsSq (coords U G-G)) * Real.sqrt (hsSq (J*F)) +
      Real.sqrt (hsSq (coords U F-F)) * Real.sqrt (hsSq (J*propagator M h*coords U G)) +
      2 * (Real.sqrt (hsSq (G-propagator L (-h)*F)) * Real.sqrt (hsSq (J*F))) +
      (h^2 * taylorCost M L) * (Real.sqrt (hsSq F) * Real.sqrt (hsSq (J*F))) := by
  let E := propagator M h
  let Y := propagator L (-h)
  let Z := remote U E Y
  have he := propagator_unitary hm.isSelfAdjoint h
  have h₁ := mul_le_mul_of_nonneg_right (signal_le hu hm hl hJ h) (hsSq_nonneg F)
  rw [mul_comm,mul_comm _ (hsSq F)] at h₁
  have h₂ := h₁.trans (split_lower F J Z)
  have h₃ := norm_sub_norm_le (tau (F*star F*J*Z)) (phi U E F G J)
  rw [norm_sub_rev] at h₃
  have h₄ := h₃.trans (lower hu he Y F G hJ)
  have h₅ := upper hu he F G hJ
  have h₆ := mul_le_mul_of_nonneg_right (remote_mean hu hm hl h)
    (mul_nonneg (Real.sqrt_nonneg (hsSq F)) (Real.sqrt_nonneg (hsSq (J*F))))
  unfold spatialCost
  unfold Z Y E at *
  linarith

end Mbl.Counting.Power

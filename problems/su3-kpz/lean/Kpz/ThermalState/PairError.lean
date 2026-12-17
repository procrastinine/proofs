import Kpz.ThermalState.Pair

/-!
# A common decay scale for local spin correlations

A spin in the middle half of the box has a macroscopic distance to
either end. If its partner has no such margin, both the finite and
bulk correlations are already small by separation. Otherwise the
comparison of nested intervals applies directly.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable {t : ℕ} {M β : ℝ} {η : Bond d} {q : One d}

namespace Buffer
variable (B : Buffer M)

/-- A slower exponential for the different fractions of a box used below. -/
def rho := Real.exp (-Real.log B.q / 64)

theorem rho_pos : 0 < B.rho := Real.exp_pos _

theorem rho_lt : B.rho < 1 := by
  rw [rho, Real.exp_lt_one_iff]
  linarith [Real.log_pos B.rate]

theorem rho_pow : B.rho^64 = B.q⁻¹ := by
  rw [rho, ← Real.exp_nat_mul]
  norm_num
  rw [show (64:ℝ) * (-Real.log B.q / 64) = -Real.log B.q by ring,
    Real.exp_neg, Real.exp_log B.qpos]

theorem unweight {x K : ℝ} (hK : 0 ≤ K) (h : x * B.q^(n/64) ≤ K) :
    x ≤ B.q * K * B.rho^n := by
  have hq := B.qpos
  have hi : x ≤ K * (B.q^(n/64))⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr h
  refine hi.trans ?_
  have hh : B.rho^(64*(n/64+1)) ≤ B.rho^n :=
    pow_le_pow_of_le_one B.rho_pos.le B.rho_lt.le (by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [pow_mul, B.rho_pow, pow_succ, inv_pow]
  exact le_of_eq (by field_simp)

/-- A prefactor accounting for either boundary and either volume. -/
def pairConstant (q : One d) := (2 * B.change + 2 * B.coeff) * ‖q‖^2

omit [NeZero d] in
theorem pairConstant_nonneg (q : One d) : 0 ≤ B.pairConstant q := by
  have hc := B.coeff_pos
  have hp := B.change_pos
  unfold pairConstant
  positivity

end Buffer

variable (B : Buffer M) (hβ : correctionBound η β ≤ M) (hz : ZeroSpin η β q)
include hβ hz

theorem pair_bulk (z : ℤ) :
    |spinCorrelation η q β z| ≤ B.q * (B.coeff * ‖q‖^2) * B.rho^(3*z.natAbs) := by
  have hc := B.coeff_pos
  exact B.unweight (by positivity) (pair_bulk_decay B hβ hz z (by omega))

theorem pair_finite (i j : Fin (n+1)) :
    ‖gibbs (η.HZ 0 (n+1)) β (loc i q * loc j q)‖ ≤
      B.q * (B.coeff * ‖q‖^2) * B.rho^(offset i j).natAbs := by
  have hc := B.coeff_pos
  exact B.unweight (by positivity) (pair_decay B hβ hz i j (by omega))

theorem pair_error_weighted (hq : qᴴ = q) (i j : Fin (edges n+1))
    (hi : innerLeft n ≤ i) (hi' : i ≤ innerRight n) :
    ‖gibbs (chainH η n) β (loc i q * loc j q) - (spinCorrelation η q β (offset i j):ℂ)‖ *
      B.q^(n/64) ≤ B.pairConstant q := by
  have hc := B.coeff_pos
  have hp := B.change_pos
  let t := n/64
  by_cases hg : t = 0 ∨ 2*t+2 ≤ (offset i j).natAbs
  · have hf := pair_decay B hβ hz i j hg
    have hb := pair_bulk_decay B hβ hz _ hg
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg B.qpos.le _)).trans ?_
    rw [add_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (add_le_add hf hb).trans ?_
    rw [Buffer.pairConstant]
    linarith [show 0 ≤ B.change * ‖q‖^2 by positivity]
  · simp only [Fin.le_def, innerLeft, innerRight, edges, margin] at hi hi'
    have hl : 3*t+2 ≤ min i.val j.val := by unfold offset at hg; unfold t at *; omega
    have hr : 3*t+1 ≤ edges n - max i.val j.val := by
      unfold offset at hg; unfold edges; unfold t at *; omega
    rw [chainH, pair_window, spinCorrelation_coe η hq]
    refine (window_error η β _ B hβ hl hr).trans ?_
    have hh := pairMatrix_norm q (offset i j).natAbs
    rw [Buffer.pairConstant]
    exact mul_le_mul (by linarith) hh (norm_nonneg _) (by positivity)

theorem pair_error (hq : qᴴ = q) (i j : Fin (edges n+1))
    (hi : innerLeft n ≤ i) (hi' : i ≤ innerRight n) :
    ‖gibbs (chainH η n) β (loc i q * loc j q) - (spinCorrelation η q β (offset i j):ℂ)‖ ≤
      B.q * B.pairConstant q * B.rho^n :=
  B.unweight (B.pairConstant_nonneg q) (pair_error_weighted B hβ hz hq i j hi hi')

end Kpz.ThermalState

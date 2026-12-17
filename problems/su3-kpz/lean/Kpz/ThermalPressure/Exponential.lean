import Kpz.ThermalPressure.FirstTwo

/-!
# Termwise Taylor expansion of a normalized matrix exponential
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [NormOneClass R]

def truncation (H X : R) (n : ℕ) (z : ℂ) :=
  ∑ k ∈ Finset.range n, ((k.factorial:ℂ)⁻¹) • (H + z • X)^k

def partialFirst (H X : R) (n : ℕ) :=
  ∑ k ∈ Finset.range n, ((k.factorial:ℂ)⁻¹) • singleWord H X k

def partialSecond (H X Y : R) (n : ℕ) :=
  ∑ k ∈ Finset.range n, ((k.factorial:ℂ)⁻¹) • doubleWord H X Y k

omit [NormOneClass R] in
lemma truncation_two (H X : R) (n : ℕ) :
    FirstTwo (truncation H X n) (partialFirst H X n) (partialSecond H X X n) := by
  unfold truncation partialFirst partialSecond
  exact FirstTwo.sum (f := fun k z => ((k.factorial:ℂ)⁻¹) • (H + z • X)^k)
    fun k _ => (power H X k).map ((k.factorial:ℂ)⁻¹ • ContinuousLinearMap.id ℂ R)

def exponent (H X : R) (z : ℂ) := NormedSpace.exp (H + z • X)

theorem truncation_limit (H X : R) :
    TendstoUniformlyOn (truncation H X) (exponent H X) atTop (ball 0 1) := by
  let f (k : ℕ) (z : ℂ) := ((k.factorial:ℂ)⁻¹) • (H + z • X)^k
  have he (k : ℕ) (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
      ‖f k z‖ ≤ (‖H‖ + ‖X‖)^k/k.factorial := by
    have hb : ‖H + z • X‖ ≤ ‖H‖ + ‖X‖ := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hz).le
    rw [show f k z = _ from rfl,norm_smul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) hb _)) (by positivity)
  apply (tendstoUniformlyOn_tsum_nat (Real.summable_pow_div_factorial _) he).congr_right
  exact fun z _ => (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (H + z • X)).tsum_eq

def secondCoeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) :=
  (2:ℂ)⁻¹ • deriv (deriv f) 0

theorem exp_derivatives (H X : R) :
    Tendsto (partialFirst H X) atTop (𝓝 (deriv (exponent H X) 0)) ∧
    Tendsto (partialSecond H X X) atTop (𝓝 (secondCoeff (exponent H X))) := by
  have hh := Disk.derivative_limit zero_lt_one (truncation_limit H X)
    (fun n => (truncation_two H X n).diff)
  have h₁ := hh 1
  have h₂ := (hh 2).const_smul ((2:ℂ)⁻¹)
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,(truncation_two H X _).linear]
    at h₁
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,(truncation_two H X _).quadratic,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at h₂
  exact ⟨h₁,h₂⟩

omit [NormOneClass R] in
lemma exponent_two (H X : R) :
    FirstTwo (exponent H X) (deriv (exponent H X) 0) (secondCoeff (exponent H X)) where
  diff :=
    (show Differentiable ℂ (NormedSpace.exp (𝔸 := R)) from
      fun z => (NormedSpace.exp_analytic z).differentiableAt).comp (FirstTwo.line H X).diff
  linear := rfl
  quadratic := by rw [secondCoeff,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

end Kpz.ThermalPressure

module

public import Squeezing.StarMoment

@[expose] public section

/-!
# Normalized binomial moments for the regression on the charge
-/

noncomputable section
namespace Squeezing.Star
open Filter
open scoped Topology

open Exchange SpinBath Finset
variable {N : ℕ}

theorem first (hN : 0 < N) : normalized N 1 = 1 := by
  simp [normalized,recursion_1,zero,hN.ne']

theorem zeroth (N : ℕ) : normalized N 0 = 1 := by simp [normalized,zero]

def value (N : ℕ) (x : Config N) := bathCharge x / Real.sqrt (N:ℝ)

theorem average (N j : ℕ) :
    (∑ x : Config N, value N x^(2*j))/(2:ℝ)^N = normalized N j := by
  simp only [value,div_pow,pow_mul (Real.sqrt (N:ℝ)),Real.sq_sqrt (Nat.cast_nonneg _),
    ←sum_div,normalized,moment]
  ring

def polynomial_2 (x : ℝ) := 3 - 2*x^1

theorem formula_2 (hN : 0 < N) : normalized N 2 = polynomial_2 (N:ℝ)⁻¹ := by
  have hn : 0 < (N:ℝ) := by positivity
  simp only [normalized,recursion_2,recursion_1,zero,polynomial_2]
  field_simp

theorem limit_2 : Tendsto (fun N => normalized N 2) atTop (𝓝 3) := by
  have hi : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hc : Continuous polynomial_2 := by unfold polynomial_2; fun_prop
  have hh := (hc.tendsto 0).comp hi
  rw [show polynomial_2 0 = 3 by norm_num [polynomial_2]] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (formula_2 hN).symm

def polynomial_3 (x : ℝ) := 15 - 30*x^1 + 16*x^2

theorem formula_3 (hN : 0 < N) : normalized N 3 = polynomial_3 (N:ℝ)⁻¹ := by
  have hn : 0 < (N:ℝ) := by positivity
  simp only [normalized,recursion_3,recursion_2,recursion_1,zero,polynomial_3]
  field_simp
  ring

theorem limit_3 : Tendsto (fun N => normalized N 3) atTop (𝓝 15) := by
  have hi : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hc : Continuous polynomial_3 := by unfold polynomial_3; fun_prop
  have hh := (hc.tendsto 0).comp hi
  rw [show polynomial_3 0 = 15 by norm_num [polynomial_3]] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (formula_3 hN).symm

def polynomial_4 (x : ℝ) := 105 - 420*x^1 + 588*x^2 - 272*x^3

theorem formula_4 (hN : 0 < N) : normalized N 4 = polynomial_4 (N:ℝ)⁻¹ := by
  have hn : 0 < (N:ℝ) := by positivity
  simp only [normalized,recursion_4,recursion_3,recursion_2,recursion_1,zero,polynomial_4]
  field_simp
  ring

theorem limit_4 : Tendsto (fun N => normalized N 4) atTop (𝓝 105) := by
  have hi : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hc : Continuous polynomial_4 := by unfold polynomial_4; fun_prop
  have hh := (hc.tendsto 0).comp hi
  rw [show polynomial_4 0 = 105 by norm_num [polynomial_4]] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (formula_4 hN).symm

def polynomial_5 (x : ℝ) := 945 - 6300*x^1 + 16380*x^2 - 18960*x^3 + 7936*x^4

theorem formula_5 (hN : 0 < N) : normalized N 5 = polynomial_5 (N:ℝ)⁻¹ := by
  have hn : 0 < (N:ℝ) := by positivity
  simp only [normalized,recursion_5,recursion_4,recursion_3,recursion_2,recursion_1,zero,polynomial_5]
  field_simp
  ring

theorem limit_5 : Tendsto (fun N => normalized N 5) atTop (𝓝 945) := by
  have hi : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hc : Continuous polynomial_5 := by unfold polynomial_5; fun_prop
  have hh := (hc.tendsto 0).comp hi
  rw [show polynomial_5 0 = 945 by norm_num [polynomial_5]] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (formula_5 hN).symm

end Squeezing.Star

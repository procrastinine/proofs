module

public import Squeezing.GraphSpinSparseRows
public import Squeezing.GraphSpinSparseError

@[expose] public section

/-!
# Angular error from the concentration of arbitrary signed rows
-/

noncomputable section
namespace Squeezing.GraphSpin.Sparse
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {B X Z : Mat N} {C η q : ℝ}

variable {r D b : ℝ}

def sizeFactor (C η : ℝ) := 1+3*C+3*squareConstant η*C^2

def angularFactor (C η : ℝ) :=
  2*Real.sqrt (squareConstant η)*(C+C)*sizeFactor C η^(1+η) + sizeFactor C η

def growth (η : ℝ) := 1-2*η-2*η^2

theorem sizeFactor_pos (hc : 0 ≤ C) (hu : η < 1/2) : 0 < sizeFactor C η := by
  have := squareConstant_pos hu
  rw [sizeFactor]
  positivity

theorem angularFactor_pos (hc : 0 ≤ C) (hu : η < 1/2) : 0 < angularFactor C η := by
  have := sizeFactor_pos hc hu
  rw [angularFactor]
  positivity

theorem growth_lower (hη : 0 ≤ η) (hu : η < 1/2) : 1-2*η-1/2 ≤ growth η := by
  rw [growth]
  linarith only [pow_le_pow_left₀ hη hu.le 2]

theorem growth_eq (η : ℝ) : growth η = -η + (1-2*η)*(1+η) := by rw [growth]; ring

namespace Rows

theorem frob_power (h : Rows B C η) (hc : 0 ≤ C) (hu : η < 1/2) (hn : 0 < N) :
    frob B ≤ squareConstant η*C^2*(N:ℝ)^(1-2*η) := by
  refine (h.frobenius hc hu).trans_eq ?_
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  rw [Real.rpow_sub hn',Real.rpow_one,mul_comm (2:ℝ) η,
    show η*2 = η*↑(2:ℕ) by push_cast; rfl,Real.rpow_mul_natCast hn'.le]
  ring

theorem cost_power (hx : Rows X C η) (hz : Rows Z C η) (hc : 0 ≤ C) (hu : η < 1/2)
    (hn : 0 < N) (hdx : GraphEnergy.diag X ≤ C) (hdz : GraphEnergy.diag Z ≤ C) :
    cost X X Z ≤ sizeFactor C η*(N:ℝ)^(1-2*η) := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_left
    (Real.one_le_rpow hN (by linarith : 0 ≤ 1-2*η)) (by positivity : 0 ≤ 1+3*C)
  rw [cost,sizeFactor]
  linear_combination 2*hx.frob_power hc hu hn + hz.frob_power hc hu hn + 2*hdx + hdz + hh

theorem gamma_bound (h : Rows B C η) (hc : 0 ≤ C) (hη : 0 ≤ η) (hu : η < 1/2)
    (hs : B.IsSymm) (hd : ∀ i, B i i = b) (hr : 0 ≤ r) :
    gamma B r ≤ 2*Real.sqrt (squareConstant η)*(C/(N:ℝ)^η)*r^(1+η) := by
  rw [gamma,mismatch_constant hd,add_zero]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h.profile hc hη hu hs hr) (by norm_num : (0:ℝ)≤2)) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_eq_rpow,show 1+η = 1/2+(1/2+η) by ring,
    Real.rpow_add_of_nonneg hr (by norm_num : (0:ℝ) ≤ 1/2) (by positivity : (0:ℝ) ≤ 1/2+η)]
  ring

theorem error_power (h : Rows B C η) (hc : 0 ≤ C) (hη : 0 ≤ η) (hu : η < 1/2)
    (hs : B.IsSymm) (hd : ∀ i, B i i = b) (hn : 0 < N) (hr : 0 ≤ r)
    (hD : 0 ≤ D) (hd' : r ≤ D*(N:ℝ)^(1-2*η)) :
    error B r ≤ (2*Real.sqrt (squareConstant η)*C*D^(1+η) + D)*(N:ℝ)^growth η := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hn' : (0:ℝ)<N := zero_lt_one.trans_le hN
  rw [error,add_mul]
  refine add_le_add ?_ ?_
  · refine (h.gamma_bound hc hη hu hs hd hr).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr hd'
        (by positivity : 0 ≤ 1+η)) (by positivity)).trans_eq ?_)
    rw [Real.mul_rpow hD (by positivity),←Real.rpow_mul hn'.le,growth_eq,
      Real.rpow_add hn',Real.rpow_neg hn'.le]
    ring
  refine (div_le_div_of_nonneg_right hd' (Real.sqrt_nonneg _)).trans ?_
  rw [Real.sqrt_eq_rpow,mul_div_assoc,←Real.rpow_sub hn']
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN (growth_lower hη hu)) hD

theorem difference (hx : Rows X C η) (hz : Rows Z C η) (hc : 0 ≤ C)
    (hη : 0 ≤ η) (hu : η < 1/2) (hs : (Z-X).IsSymm) (hd : ∀ i, (Z-X) i i = b)
    (hn : 0 < N) (hdx : GraphEnergy.diag X ≤ C) (hdz : GraphEnergy.diag Z ≤ C) :
    error (Z-X) (cost X X Z) ≤ angularFactor C η*(N:ℝ)^growth η :=
  (hz.sub hx).error_power (add_nonneg hc hc) hη hu hs hd hn (cost_pos _ _ _).le
    (sizeFactor_pos hc hu).le (hx.cost_power hz hc hu hn hdx hdz)

end Rows

end Squeezing.GraphSpin.Sparse

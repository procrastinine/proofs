module

public import Squeezing.QuarticThermalDistance

@[expose] public section

/-!
# Detailed balance for the energy changes of one spin
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type}

variable {g : ι → ℝ} {P : ι → ι → ℝ}

def gap (g : ι → ℝ) (i j : ι) := g j - g i
def tilt (g : ι → ℝ) (i j : ι) := Real.tanh (gap g i j / 2)

def Balance (g : ι → ℝ) (P : ι → ι → ℝ) : Prop :=
  ∀ i j, P j i = Real.exp (gap g i j) * P i j

theorem gap_swap (g : ι → ℝ) (i j : ι) : gap g j i = -gap g i j := (neg_sub _ _).symm

theorem tilt_swap (g : ι → ℝ) (i j : ι) : tilt g j i = -tilt g i j := by
  rw [tilt,tilt,gap_swap,neg_div,Real.tanh_neg]

theorem tilt_le (g : ι → ℝ) (i j : ι) : |tilt g i j| ≤ 1 := by
  unfold tilt
  rw [Real.tanh_eq_sinh_div_cosh,abs_div,abs_of_pos (Real.cosh_pos _),
    div_le_iff₀ (Real.cosh_pos _),one_mul]
  let x := gap g i j / 2
  change |Real.sinh x| ≤ Real.cosh x
  rw [abs_le]
  constructor <;> linarith only [Real.cosh_add_sinh x,Real.cosh_sub_sinh x,
    Real.exp_pos x,Real.exp_pos (-x)]

theorem detailed_factor (x : ℝ) :
    Real.exp x * (1-Real.tanh (x/2)) = 1 + Real.tanh (x/2) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos (x/2)).ne'
  rw [one_sub_div hc,one_add_div hc,←mul_div_assoc,Real.cosh_sub_sinh,
    Real.cosh_add_sinh,←Real.exp_add,show x + -(x/2) = x/2 by ring]

variable [Fintype ι]

theorem boltzmann_ratio (g : ι → ℝ) (i j : ι) :
    law g (-1) j = Real.exp (gap g i j) * law g (-1) i := by
  rw [law,law,boltzmann,boltzmann,neg_neg,one_mul,one_mul,←mul_div_assoc,
    ←Real.exp_add,gap,sub_add_cancel]

namespace Balance
variable (h : Balance g P)
include h

omit [Fintype ι] in
theorem symmetric (i j : ι) :
    P j i * (1+tilt g j i) = P i j * (1+tilt g i j) := by
  rw [h i j,tilt_swap,←sub_eq_add_neg,mul_comm (Real.exp _),mul_assoc,
    tilt,detailed_factor]

omit [Fintype ι] in
theorem antisymmetric (i j : ι) :
    P j i * gap g j i * (1+tilt g j i) = -(P i j * gap g i j * (1+tilt g i j)) := by
  rw [mul_right_comm,mul_right_comm (P i j),h.symmetric,gap_swap,mul_neg]

theorem exchange {H : ι → ι → ℝ} (hs : ∀ i j, H j i = -H i j) (f : ι → ℝ) :
    (∑ i, ∑ j, P i j * (1+tilt g i j) * H i j * f i) =
      1/2 * ∑ i, ∑ j, P i j * (1+tilt g i j) * H i j * (f i - f j) := by
  let a := fun i j => P i j * (1+tilt g i j) * H i j
  have he : (∑ i, ∑ j, a i j * f j) = -(∑ i, ∑ j, a i j * f i) := by
    rw [Finset.sum_comm]
    simp only [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [show a j i = -a i j by unfold a; rw [h.symmetric,hs,mul_neg],neg_mul]
  change (∑ i, ∑ j, a i j * f i) = 1/2 * ∑ i, ∑ j, a i j * (f i - f j)
  simp only [mul_sub,Finset.sum_sub_distrib,he]
  ring

/-- Integration by parts for a reversible transition measure, with no
restriction on the test or on the size of an energy step. -/
theorem pair (f : ι → ℝ) :
    -(∑ i, ∑ j, P i j * gap g i j * f i) =
      (∑ i, ∑ j, P i j * gap g i j * tilt g i j * f i) +
      1/2 * ∑ i, ∑ j, P i j * gap g i j * (1+tilt g i j) * (f j - f i) := by
  have he := h.exchange (gap_swap g) f
  have hx (i j : ι) :
      P i j * gap g i j * (1+tilt g i j) * (f j-f i) =
      -(P i j * (1+tilt g i j) * gap g i j * (f i-f j)) := by ring
  simp only [hx,Finset.sum_neg_distrib,mul_neg,←he]
  have hy (i j : ι) :
      P i j * (1+tilt g i j) * gap g i j * f i =
        P i j * gap g i j * f i + P i j * gap g i j * tilt g i j * f i := by ring
  simp only [hy,Finset.sum_add_distrib]
  ring

theorem second_exchange (f : ι → ℝ) :
    (∑ i, ∑ j, P i j * gap g i j ^ 2 * (1+tilt g i j) * f i) =
    (∑ i, ∑ j, P i j * gap g i j ^ 2 * (1-tilt g i j ^ 2) * f i) +
    1/2 * ∑ i, ∑ j, P i j * (1+tilt g i j) * (tilt g i j * gap g i j ^ 2) *
      (f i-f j) := by
  have hs (i j : ι) : tilt g j i * gap g j i^2 = -(tilt g i j * gap g i j^2) := by
    rw [tilt_swap,gap_swap,neg_sq,neg_mul]
  rw [←h.exchange (H:=fun i j => tilt g i j * gap g i j^2) hs f]
  simp only [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Balance

end Squeezing.GraphEnergy.Radial

module

public import Squeezing.DiagonalPressureReverse
public import Squeezing.VelocityEnergy
public import Squeezing.GraphEnergyMeanPinch

@[expose] public section

/-!
# Removing a noncommuting exponential tilt

The Hermitian part of a similarity transform has no linear correction.
An iterated commutator bound controls the quadratic remainder uniformly
in the dimension. The scale multiplying the Hamiltonian is kept separate
so that it does not shrink the allowed interval for the applied field.
-/

noncomputable section
namespace Squeezing.GraphEnergy.TorqueChernoff
open ChainOperators GuardHilbert HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity Velocity.Pointer Ward GibbsSymmetry
  TowerIdentity QuarticThermal.Distance
open ProductEnergy (logZ logZ_eq)
open DiagonalPressure (deformed deformed_symm)
open scoped InnerProductSpace
open Finset

variable {N k l : ℕ} {H G X D : Op N} {β x R K L J B M c q : ℝ}


theorem scaled_expo (D : Op N) (x a : ℝ) :
    expo ((x:ℂ) • D) (a:ℂ) = expo D ((a*x:ℝ):ℂ) := by
  rw [expo,expo,smul_smul,Complex.ofReal_mul]

theorem half_tilt (w : Nested D H R L) (hr : 0 < R) (hl : 0 ≤ L)
    (hx : L*|x| ≤ R) :
    ‖expo D ((x/2:ℝ):ℂ)*H*expo D ((-x/2:ℝ):ℂ) -
      (H + ((x/2:ℝ):ℂ) • (D*H-H*D))‖ ≤ L^2*x^2/2 := by
  have he : ‖((x/2:ℝ):ℂ)‖ = |x|/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hp := w.remainder hr hl (z:=((x/2:ℝ):ℂ)) (by rw [he]; linarith only [hx])
  rw [he,div_pow,sq_abs] at hp
  rw [neg_div,Complex.ofReal_neg]
  exact hp.trans_eq (by ring)

theorem symmetrized (w : Nested D H R L) (hr : 0 < R) (hl : 0 ≤ L)
    (hx : L*|x| ≤ R) :
    ‖((1/2:ℝ):ℂ) • (expo D ((x/2:ℝ):ℂ)*H*expo D ((-x/2:ℝ):ℂ) +
      expo D ((-x/2:ℝ):ℂ)*H*expo D ((x/2:ℝ):ℂ)) - H‖ ≤ L^2*x^2/2 := by
  let P := expo D ((x/2:ℝ):ℂ)*H*expo D ((-x/2:ℝ):ℂ)
  let Q := expo D ((-x/2:ℝ):ℂ)*H*expo D ((x/2:ℝ):ℂ)
  let A := ((x/2:ℝ):ℂ) • (D*H-H*D)
  have hp : ‖P - (H+A)‖ ≤ L^2*x^2/2 := half_tilt w hr hl hx
  have hq : ‖Q - (H-A)‖ ≤ L^2*x^2/2 := by
    have he := half_tilt w hr hl (x:=-x) (by rwa [abs_neg])
    rw [neg_neg,neg_sq,neg_div,Complex.ofReal_neg,show H + (-((x/2:ℝ):ℂ)) • (D*H-H*D) = H-A by unfold A; module] at he
    unfold Q A
    rw [neg_div,Complex.ofReal_neg]
    exact he
  have he : ((1/2:ℝ):ℂ) • (P+Q) - H =
      ((1/2:ℝ):ℂ) • ((P-(H+A))+(Q-(H-A))) := by
    push_cast
    module
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hp hq))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

theorem deformation (w : Nested D H R L) (hr : 0 < R) (hl : 0 ≤ L)
    (hx : L*|x| ≤ R) (q : ℝ) :
    ‖deformed ((q:ℂ) • H) ((x:ℂ) • D) - ((q:ℂ) • H + (x:ℂ) • D)‖ ≤
      |q| * (L^2*x^2/2) := by
  have he := symmetrized w hr hl hx
  rw [deformed,add_comm ((q:ℂ) • H),add_sub_add_left_eq_sub,
    scaled_expo,scaled_expo,show (1/2:ℝ)*x = x/2 by ring,show (-1/2:ℝ)*x = -x/2 by ring]
  have hop (A B : Op N) : ((1/2:ℝ):ℂ) • ((q:ℂ) • A + (q:ℂ) • B) - (q:ℂ) • H =
      (q:ℂ) • (((1/2:ℝ):ℂ) • (A+B) - H) := by module
  rw [GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,
    GibbsSymmetry.scalar_mul,hop,norm_smul,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)


end Squeezing.GraphEnergy.TorqueChernoff

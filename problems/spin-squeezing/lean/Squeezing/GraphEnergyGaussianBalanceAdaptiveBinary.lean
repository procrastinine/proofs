module

public import Squeezing.GraphEnergyGaussianBalanceResolution
public import Squeezing.WeightedSpectrum

@[expose] public section

/-!
# Binary measurement of a spin-invariant contraction

A self-adjoint contraction is the difference of the effects of a
two-outcome measurement. Spectral calculus keeps both measurement
amplitudes in the same commutant as the contraction.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius

variable {N : ℕ} {w : Magnet N} {β a D : ℝ}
open Finset
variable {m : ℝ}
variable {X Y T : Op N}
variable {ι : Type} [Fintype ι] {f : w.Frame}


open WeightedTorque

theorem eval_commute (v : WeightedTorque.Spectrum T) (h : T.toLinearMap.IsSymmetric)
    (hc : Commute X T) (g : ℝ → ℝ) : Commute X (v.eval g) := by
  change X * v.eval g = v.eval g * X
  apply Velocity.on_basis v.v
  intro i
  rw [mul_apply_eq_comp,v.action,map_smul,mul_apply_eq_comp]
  apply v.v.repr.injective
  ext j
  rw [v.v.repr_apply_apply,v.v.repr_apply_apply,inner_smul_right,
    WeightedTorque.Spectrum.eval,Velocity.spectral_coeff]
  have he : ⟪T (v.v j),X (v.v i)⟫_ℂ = ⟪v.v j,T (X (v.v i))⟫_ℂ := h _ _
  rw [v.level,←mul_apply_eq_comp,hc.symm.eq,mul_apply_eq_comp,v.level,map_smul,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal] at he
  rcases eq_or_ne ⟪v.v j,X (v.v i)⟫_ℂ 0 with hz|hz
  · simp only [hz,mul_zero]
  rw [show v.e j = v.e i from Complex.ofReal_injective (mul_right_cancel₀ hz he)]

def binaryRoot (b : Bool) (x : ℝ) :=
  if b then Real.sqrt ((1+x)/2) else Real.sqrt ((1-x)/2)

theorem binary_sum {x : ℝ} (hx : |x| ≤ 1) :
    binaryRoot true x * binaryRoot true x + binaryRoot false x * binaryRoot false x = 1 := by
  rw [←sq,←sq,show binaryRoot true x = Real.sqrt ((1+x)/2) by rfl,
    show binaryRoot false x = Real.sqrt ((1-x)/2) by rfl,
    Real.sq_sqrt (by linarith only [(abs_le.mp hx).1]),
    Real.sq_sqrt (by linarith only [(abs_le.mp hx).2])]
  ring

theorem binary_diff {x : ℝ} (hx : |x| ≤ 1) :
    binaryRoot true x * binaryRoot true x - binaryRoot false x * binaryRoot false x = x := by
  rw [←sq,←sq,show binaryRoot true x = Real.sqrt ((1+x)/2) by rfl,
    show binaryRoot false x = Real.sqrt ((1-x)/2) by rfl,
    Real.sq_sqrt (by linarith only [(abs_le.mp hx).1]),
    Real.sq_sqrt (by linarith only [(abs_le.mp hx).2])]
  ring

theorem binary_resolution (h : T.toLinearMap.IsSymmetric) (hn : ‖T‖ ≤ 1)
    (hq : Commute w.Q T) (ha : Commute w.A T) :
    ∃ s : Resolution w Bool,
      s.op true * s.op true - s.op false * s.op false = T := by
  let v := WeightedTorque.diagonalize h
  let b := fun j => v.eval (binaryRoot j)
  have hs : ∑ j, b j*b j = 1 := by
    rw [Fintype.sum_bool]
    unfold b
    rw [←v.mul,←v.mul,←v.add]
    apply Velocity.on_basis v.v
    intro i
    rw [v.action,binary_sum ((v.size i).trans hn),Complex.ofReal_one,one_smul,one_apply_eq_self]
  refine ⟨⟨b,fun _ => v.adjoint _,hs,fun _ => eval_commute v h hq _,
    fun _ => eval_commute v h ha _⟩,?_⟩
  change v.eval _ * v.eval _ - v.eval _ * v.eval _ = T
  rw [←v.mul,←v.mul,←v.sub]
  apply Velocity.on_basis v.v
  intro i
  rw [v.action,binary_diff ((v.size i).trans hn),v.level]


end Squeezing.GraphEnergy.Gaussian.Balance

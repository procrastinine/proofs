module

public import Kpz.Profile.WaveSchurCanonical
public import Kpz.Profile.WaveSchurLaw
public import Kpz.Profile.WaveSquareFourier
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The shift on continuous functions and the weight in the first column
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open ContinuousLinearMap
open scoped lp InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Schur.HalfLine

open UniformColour.Certificate.Square.Circle

attribute [local instance] nontrivial_space

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

open Axis


abbrev Functions := C(Point,ℂ)

abbrev embed : Functions →L[ℂ] Space := ContinuousMap.toLp 2 law ℂ

def coordinate : Functions := fourier 1
def inverse : Functions := fourier (-1)

lemma circle_one (x : Point) : ‖coordinate x‖ = 1 := Circle.norm_coe _

lemma nz (x : Point) : coordinate x ≠ 0 := Circle.coe_ne_zero _

lemma inverse_apply (x : Point) : inverse x = (coordinate x)⁻¹ := by
  unfold inverse coordinate
  rw [fourier_neg,fourier_one,← Circle.coe_inv_eq_conj, Circle.coe_inv]

lemma inv_mul (f : Functions) : coordinate * (inverse * f) = f := by
  ext x
  rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,inverse_apply,mul_inv_cancel_left₀ (nz x)]

def cosine : Functions := (-1/2:ℝ) • (coordinate * coordinate + inverse * inverse)

def ground (b : ℝ → ℕ → ℝ) (t : ℝ) : Functions :=
  scale b t • NormedSpace.exp (t • cosine)

lemma exp_value (t : ℝ) (x : Point) :
    NormedSpace.exp (t • cosine) x = weight t (coordinate x) := by
  have he := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
    (ContinuousMap.evalCLM ℂ x).continuous (t • cosine)
  change NormedSpace.exp (t • cosine) x = NormedSpace.exp ((t • cosine) x) at he
  rw [he,← Complex.exp_eq_exp_ℂ,weight]
  congr 1
  simp only [cosine,ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
    Complex.real_smul,inverse_apply]
  push_cast
  ring

lemma ground_value (b : ℝ → ℕ → ℝ) (t : ℝ) (x : Point) :
    ground b t x = (scale b t : ℂ) * weight t (coordinate x) := by
  rw [ground,ContinuousMap.smul_apply,Complex.real_smul,exp_value]

lemma ground_start (b : ℝ → ℕ → ℝ) : embed (ground b 0) = basis 0 := by
  rw [mode_basis]
  apply congrArg embed
  ext x
  simp [ground_value,weight,scale_zero]

variable {b : ℝ → ℕ → ℝ} (h : ScalarFlow b) {x : ℝ}

include h

lemma mode_shift (f : Functions) : motion b 0 (embed f) = embed (coordinate * f) := by
  apply test basis
  intro i
  rw [backshift (shift_mode h),mode_basis,mode_basis]
  unfold embed
  rw [ContinuousMap.inner_toLp,ContinuousMap.inner_toLp]
  apply integral_congr_ae
  filter_upwards with y
  rw [ContinuousMap.mul_apply]
  change f y * conj (mode (i-1) y) = mode 1 y * f y * conj (mode i y)
  rw [mode_sub]
  ring

lemma mode_back (f : Functions) : star (motion b 0) (embed f) = embed (inverse * f) := by
  have hc := mode_shift h (inverse * f)
  rw [inv_mul] at hc
  rw [← hc,← mul_apply_eq_comp,Unitary.star_mul_self_of_mem (unitary_shift h),one_apply_eq_self]

lemma ground_deriv (hx : 0 ≤ x) : HasDerivAt (ground b)
    (-b x 1 • ground b x + cosine * ground b x) x := by
  refine ((scale_deriv h hx).smul (hasDerivAt_exp_smul_const' cosine x)).congr_deriv ?_
  simp only [ground,smul_smul,mul_smul_comm]
  exact add_comm _ _

end Kpz.Profile.Schur.HalfLine

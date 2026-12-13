module

public import Squeezing.SharpPressureBasis
public import Squeezing.GraphEnergyVolumeEntropy

@[expose] public section

/-!
# Product basis along an arbitrary planar axis

A common phase in the single-site spinor selects the direction of
polarization. The tensor eigenbasis then has exactly the same labels
as the product in the x direction.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Volume
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace
open Finset

open Exchange ThermalQuench GraphDynamics GibbsSymmetry
variable {N : ℕ} {x y p β J Jz : ℝ} {A : Single} {i j : Fin N}
variable {P : Mat N}


def phase (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*Complex.I

theorem phase_unit (h : x^2+y^2 = 1) : phase x y * star (phase x y) = 1 := by
  have he : (x:ℂ)^2+(y:ℂ)^2 = 1 := by exact_mod_cast h
  simp only [phase,star_add,star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
  linear_combination he - (y:ℂ)^2 * Complex.I_sq

def axis (x y : ℝ) : Single := fun a b => (x:ℂ)*X a b + (y:ℂ)*Y a b

theorem axis_spinor (h : x^2+y^2 = 1) (s b : Bool) :
    (∑ a, axis x y b a * SharpPressure.phased (phase x y) s a) =
      (sgn s:ℂ)*SharpPressure.phased (phase x y) s b := by
  have he : (x:ℂ)^2+(y:ℂ)^2 = 1 := by exact_mod_cast h
  cases s <;> cases b <;>
    norm_num [axis,SharpPressure.phased,HybridProduct.amp,basisPhase,sgn,X,Y,sign,phase,
      div_eq_mul_inv] <;>
    linear_combination (((Real.sqrt 2:ℝ):ℂ)⁻¹)*he -
      ((y:ℂ)^2*((Real.sqrt 2:ℝ):ℂ)⁻¹)*Complex.I_sq

theorem axis_basis (N : ℕ) (h : x^2+y^2 = 1) :
    ∃ b : OrthonormalBasis (Config N) ℂ (Space N),
      ∀ z i, localOp (axis x y) i (b z) = (sgn (z i):ℂ) • b z := by
  classical
  let u : Fin N → Bool → Bool → ℂ := fun _ => SharpPressure.phased (phase x y)
  have hu (i : Fin N) (s t : Bool) : (∑ b, u i t b * star (u i s b)) = if s=t then 1 else 0 :=
    SharpPressure.phased_inner (phase_unit h) s t
  have hon : Orthonormal ℂ (SharpPressure.productVector u) := by
    apply orthonormal_iff_ite.mpr
    intro z v
    rw [PiLp.inner_apply]
    change (∑ a : Config N, (∏ i, u i (v i) (a i)) * star (∏ i, u i (z i) (a i))) = _
    simp_rw [star_prod,←prod_mul_distrib]
    rw [←Fintype.prod_sum (fun (i : Fin N) (b : Bool) => u i (v i) b * star (u i (z i) b))]
    simp_rw [hu]
    rw [Fintype.prod_ite_zero]
    simp [funext_iff]
  have hd : Fintype.card (Config N) = Module.finrank ℂ (Space N) := by
    simp [Space,finrank_euclideanSpace]
  have hsp := (basisOfOrthonormalOfCardEqFinrank hon hd).span_eq
  rw [coe_basisOfOrthonormalOfCardEqFinrank] at hsp
  refine ⟨OrthonormalBasis.mk hon hsp.ge,fun z i => ?_⟩
  rw [OrthonormalBasis.coe_mk]
  exact SharpPressure.local_vector z i (axis_spinor h)

theorem axis_eq (x y : ℝ) (i : Fin N) :
    localOp (axis x y) i = (x:ℂ) • localOp X i + (y:ℂ) • localOp Y i := by
  apply ContinuousLinearMap.ext
  intro a
  apply PiLp.ext
  intro b
  simp only [add_apply,smul_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    localOp_apply,axis,add_mul,mul_assoc,sum_add_distrib,mul_sum]

end Squeezing.GraphEnergy.Volume

module

public import Squeezing.GraphDynamicsFamily
public import Squeezing.GraphEnergyRegularCost
public import Squeezing.GraphCostReadout

@[expose] public section

/-!
# The literal XXZ Hamiltonian and the constant energy shift
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open scoped InnerProductSpace

variable {N l k : ℕ}


open GraphEnergy GraphCost Conjecture SpinTraces OAT

/-- A common spatial profile for all components. The factor one half
accounts for the ordered sum over sites. -/
def xxz (K : Op N) (J Jz : ℝ) (P : Mat N) : Op N :=
  K - ((1/2:ℝ):ℂ) • V (J • P) (J • P) (Jz • P)

def offset (N : ℕ) (J : ℝ) : ℝ := J/2 * (N/2*(N/2+1)/N)

theorem profile_split (P : Mat N) (J : ℝ) :
    J • P = residual P J + J • uniform N := by rw [GraphEnergy.residual,smul_sub,sub_add_cancel]

theorem model_eq (K : Op N) (J Jz : ℝ) (P : Mat N) :
    model K J (J-Jz) (residual P J) (residual P Jz) =
    xxz K J Jz P + (offset N J:ℂ) • (1:Op N) := by
  rw [xxz,profile_split P J,profile_split P Jz,V_add,model,generator,deficit,GraphCost.ideal,offset]
  have he : V (J • uniform N) (J • uniform N) (Jz • uniform N) =
      (J:ℂ) • ((((N:ℝ)⁻¹:ℝ):ℂ) • casimir N) -
        ((J-Jz:ℝ):ℂ) • ((((N:ℝ)⁻¹:ℝ):ℂ) • jz N^2) := by
    rw [V,component_scale,component_scale,component_scale,←V_uniform,V,component_uniform,
      component_uniform,component_uniform,←z_halfSpin,Complex.ofReal_sub]
    module
  rw [he,Complex.ofReal_mul,show (J-Jz)/(2*N) = 1/2*(J-Jz)*(N:ℝ)⁻¹ by ring]
  push_cast
  module

theorem quench_offset (A : Op N) (c t : ℝ) :
    quench (A + (c:ℂ) • (1:Op N)) t = quench A t := by
  let B := (c:ℂ) • (1:Op N)
  have hb : B.toLinearMap.IsSymmetric := by
    intro v w
    change ⟪B v,w⟫_ℂ = ⟪v,B w⟫_ℂ
    dsimp only [B]
    rw [smul_apply,smul_apply,one_apply_eq_self,one_apply_eq_self,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  have he (Z : Op N) : Commute B Z :=
    HybridQuench.commute_scalar (Commute.one_left _) _
  have hc := Mixed.propagator_commutes (he (Mixed.projector (plusX N))) t
  have hu := (Unitary.mem_iff.mp (Mixed.propagator_unitary hb t)).2
  change quench (A+B) t = _
  rw [quench,quench,←Mixed.evolve_projector,←Mixed.evolve_projector,Mixed.evolve,
    Mixed.evolve,MixedNoise.propagator_add (he A).symm,star_mul,
    mul_assoc (Mixed.propagator A t) (Mixed.propagator B t),hc.eq,
    ←mul_assoc (Mixed.propagator A t),mul_assoc (_ * _) (Mixed.propagator B t),
    ←mul_assoc (Mixed.propagator B t),hu,one_mul]

theorem quench_xxz (K : Op N) (J Jz t : ℝ) (P : Mat N) :
    quench (model K J (J-Jz) (residual P J) (residual P Jz)) t =
      quench (xxz K J Jz P) t := by
  rw [model_eq,quench_offset]

theorem transverse_component (K : Op N) (J : ℝ) (P : Mat N) :
    xxz K J 0 P = K - ((J/2:ℝ):ℂ) • (component X P + component Y P) := by
  rw [xxz,V,component_scale,component_scale,component_scale]
  push_cast
  module

end Squeezing.GraphDynamics

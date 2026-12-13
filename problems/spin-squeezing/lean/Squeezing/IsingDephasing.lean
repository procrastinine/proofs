module

public import Squeezing.IsingGraphBound
public import Squeezing.ChargeLimitSign
public import Squeezing.ChargeLimitAlignment
public import Squeezing.GraphCostBridge

@[expose] public section

/-!
# Independent partial polarization under arbitrary pair interactions
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}

namespace Angles
variable (d : Angles N)
open GuardHilbert Protection Conjecture
open Complex (I)
open MixedNoise ChargeLimit HybridGibbs Velocity.Pointer

def released (p : ℝ) := dephase p (projector d.ket)

theorem polarized_quench (p t : ℝ) :
    evolve (propagator d.H t) (Mixed.state N p 0) = (d.scale t).released p := by
  have he : propagator d.H t = diagonal (fun b => phase (-((d.scale t).energy b))) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [GraphCost.propagator_eq,d.evolution]
  rw [←dephase_initial,he,←dephase_diagonal,evolve_projector]
  rfl

theorem rotated_release (p t : ℝ) :
    evolve (FieldRotation.rot t) (d.released p) = (d.shift t).released p := by
  have he := FieldRotation.field_state d.H d.conserved t 1 (plusX N)
  rw [←d.shift_H t,quench,quench,scale_one,scale_one,mul_one] at he
  unfold released
  rw [FieldRotation.rot,←dephase_diagonal,evolve_projector,he]
  rfl

theorem pure_mean (A : Op N) : mean (projector d.ket) A = expval A d.ket := by
  rw [mean,projector_trace]
  rfl

theorem pure_release : d.released 1 = projector d.ket := by
  rw [released]
  apply element_ext
  intro x y
  simp [dephase_element,multiplier]

theorem centered (hn : 2 ≤ N) (hy : expval (jy N) d.ket = 0) (hp : 0 ≤ p) (hb : p ≤ 1) :
    Centered (d.released p) := by
  have he : mean (d.released p) (jy N) = 0 := by
    have hh : jy N = ∑ i, siteY (N:=N) i := rfl
    have ht : mean (d.released p) (jy N) = p*mean (projector d.ket) (jy N) := by
      simp only [released,hh,mean_sum,(y_row _).mean,←Finset.mul_sum]
    rw [ht,d.pure_mean,hy,mul_zero]
  have hk := d.polarized_quench p 1
  rw [scale_one] at hk
  rw [←hk] at he ⊢
  exact centered_unitary (propagator_unitary d.hermitian 1)
    (propagator_commutes d.conserved 1) hp hb hn he

theorem pure_centered (hn : 2 ≤ N) (hy : expval (jy N) d.ket = 0) :
    Centered (projector d.ket) := by
  rw [←d.pure_release]
  exact d.centered hn hy zero_le_one le_rfl

theorem detector_power (hn : 2 ≤ N) (hy : expval (jy N) d.ket = 0) (u v : ℝ) :
    d.power u v 0 =
      N * (secondY (projector d.ket)*u^2 + 2*cross (projector d.ket)*u*v + v^2) := by
  have h := d.pure_centered hn hy
  have he := transverse_normalized (projector d.ket) u v
  rw [secondZ_eq h.size h.axial,one_mul] at he
  have hyz : expval (transverse N u v) d.ket = 0 := by
    rw [←d.pure_mean,transverse_mean,h.y,h.z,mul_zero,mul_zero,add_zero]
  rw [←he,d.aligned_readout hy,d.pure_mean,GuardHilbert.variance,hyz]
  have := h.size
  field_simp
  ring_nf
  rfl

end Angles

end Squeezing.Ising

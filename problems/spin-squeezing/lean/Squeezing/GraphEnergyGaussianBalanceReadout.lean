module

public import Squeezing.GraphEnergyGaussianBalanceConditionalVariance
public import Squeezing.QuarticThermalSpectatorMoment

@[expose] public section

/-!
# Operator formulas for the charge readout

The conditional moments are normalized joint Gibbs expectations of
powers of the conserved operator. This removes the choice of energy
basis from the susceptibility statement.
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


theorem slice_moment (hf : Lattice f) (T : Op N) (β : ℝ) (k : ℕ) :
    (∑ i ∈ range (N+1), gibbs w.H (T * slice f (site N i)) β * coordinate N i^k) =
      step N^k * gibbs w.H (T*w.Q^k) β := by
  simp only [f.weighted,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨i,hi,he⟩ := hf j
  rw [sum_eq_single_of_mem i hi]
  · rw [expval,expval,mul_apply_eq_comp,mul_apply_eq_comp,slice_level,ite_eq_left he,
      QuarticThermal.Spectator.power_eigen (f.hq j),map_smul,inner_smul_right,
      Complex.re_ofReal_mul,coordinate,he]
    ring
  intro l _ hl
  have hx : f.charge j ≠ site N l := fun h => hl (site_injective N (h.symm.trans he))
  simp only [expval,mul_apply_eq_comp,slice_level,ite_eq_right hx,map_zero,
    inner_zero_right,Complex.zero_re,mul_zero,zero_mul]

def readoutMoment (H Q T : Op N) (β : ℝ) (k : ℕ) :=
  step N ^ k * gibbs H (T * Q^k) β / gibbs H T β

def readoutVariance (H Q T : Op N) (β : ℝ) :=
  (gibbs H (T*Q^2) β / gibbs H T β - (gibbs H (T*Q) β / gibbs H T β)^2)/N

namespace Resolution

variable (s : Resolution w ι)

theorem readout_moment (hf : Lattice f) (β : ℝ) (k : ℕ) (l : ι) :
    s.conditional f β k l = readoutMoment w.H w.Q (s.op l*s.op l) β k := by
  simp only [conditional,law,slice_moment hf,weight,readoutMoment]

theorem readout_variance (hf : Lattice f) (β : ℝ) (l : ι) :
    s.conditionalVariance f β l = readoutVariance w.H w.Q (s.op l*s.op l) β := by
  rw [conditionalVariance,s.readout_moment hf,s.readout_moment hf,readoutMoment,readoutMoment,
    pow_one,pow_one,div_pow,mul_pow,step_sq,readoutVariance]
  ring

end Resolution

def trivial (w : Magnet N) : Resolution w Unit where
  op _ := 1
  self _ := star_one _
  complete := by simp
  charge _ := Commute.one_right _
  raise _ := Commute.one_right _

theorem trivial_weight (hf : Lattice f) (β : ℝ) : (trivial w).weight β () = 1 := by
  simpa using (trivial w).sum_weight hf β

theorem trivial_conditional (hf : Lattice f) (β : ℝ) (k : ℕ) :
    (trivial w).conditional f β k () = moment f β k := by
  have he (i : ℕ) : (trivial w).law f β () i = mass f β (site N i) := by
    simpa using (trivial w).sum_charge f β i
  simp only [Resolution.conditional,he,trivial_weight hf,div_one]
  exact sector_sum hf β (fun x => (step N*x)^k)


end Squeezing.GraphEnergy.Gaussian.Balance

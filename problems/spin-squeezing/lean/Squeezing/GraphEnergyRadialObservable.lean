module

public import Squeezing.GraphEnergyRadialPermutation
public import Squeezing.Rotational

@[expose] public section

/-!
# Positive tests for the joint measurement of spin and charge
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField Sharp
open WeightedTorque (bound_single bounds_pair prefactor logZ_bounds mismatch_thermal)
open HybridGibbs Mixed MixedNoise Velocity.Pointer ProductEnergy GraphDynamics
open Layer.Thermal (pressure Ordered)
variable {P : Mat N} {A : Single} {u v c m J Jz β t : ℝ}

open RotationSpectrum (Magnet)
open Gaussian (system tailCost)

open Gaussian (charge step level)
open GraphSpin (P_hermitian P_idem P_commute P_sum P_level P_casimir)

open HybridQuench GibbsSymmetry
variable {D : Op N} {i j k l : Fin N}

def test (N l : ℕ) (a : ℝ → ℝ) :=
  GraphSpin.P N l * Axial.profile N (fun z => a (step N * z))

theorem spatial_charge (N : ℕ) : SpatiallyInvariant (jz N) :=
  fun p => ContinuousLinearMap.ext (permute_charge p)

theorem spatial_casimir (N : ℕ) : SpatiallyInvariant (casimir N) :=
  fun p => (((jx_invariant N p).pow_right 2).add_right
    ((transverse_invariant N 1 0 p).pow_right 2)).add_right ((spatial_charge N p).pow_right 2)

theorem test_spatial (N l : ℕ) (a : ℝ → ℝ) : SpatiallyInvariant (test N l a) :=
  fun p => (P_commute l (spatial_casimir N p).symm).symm.mul_right
    (Rotational.commute_profile (spatial_charge N p) _)

theorem test_nonneg (N l : ℕ) {a : ℝ → ℝ} (ha : ∀ q, 0 ≤ a q) :
    0 ≤ test N l a := by
  let b := fun z => Real.sqrt (a (step N*z))
  have hb : star (Axial.profile N b) = Axial.profile N b :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (Axial.profile_symmetric _ _)
  have hp : star (GraphSpin.P N l) = GraphSpin.P N l :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (P_hermitian _ _)
  have he : Axial.profile N b * Axial.profile N b =
      Axial.profile N (fun z => a (step N*z)) := by
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro x
    rw [mul_apply_eq_comp,Axial.profile_apply,Axial.profile_apply,Axial.profile_apply,
      ←mul_assoc,←Complex.ofReal_mul,←sq,Real.sq_sqrt (ha _)]
  have hc := Rotational.commute_profile (P_commute l (Rotational.total_spin N).z) b
  have hh := gram_nonneg (Axial.profile N b * GraphSpin.P N l)
  rw [star_mul,hb,hp,←mul_assoc,mul_assoc _ (GraphSpin.P N l) (GraphSpin.P N l),P_idem,←hc.eq,
    mul_assoc,he] at hh
  exact hh

theorem test_apply (f : (system J Jz P).Frame) (l : ℕ) (a : ℝ → ℝ) (i : f.ι) :
    test N l a (f.B i) = (a (charge f i):ℂ) • GraphSpin.P N l (f.B i) := by
  have hq : jz N (f.B i) = (f.charge i:ℂ) • f.B i := f.hq i
  rw [test,mul_apply_eq_comp,Axial.profile_eigen _ hq,map_smul]
  rfl

theorem test_casimir (N l : ℕ) (a : ℝ → ℝ) :
    test N l a * casimir N = (GraphSpin.value N l:ℂ) • test N l a := by
  rw [test,mul_assoc,←(Rotational.commute_profile (Rotational.total_spin N).z _).eq,
    ←mul_assoc,P_casimir,scalar_mul]

theorem uniform_split (N : ℕ) (J Jz : ℝ) :
    coupling (uniform N) J Jz =
      ((J/(N:ℝ):ℝ):ℂ) • casimir N + ((Jz-J:ℝ):ℂ) • component Z (uniform N) := by
  calc
    _ = (J:ℂ) • V (uniform N) (uniform N) (uniform N) +
        ((Jz-J:ℝ):ℂ) • component Z (uniform N) := by
      rw [generator,plane,V,Complex.ofReal_sub]
      module
    _ = _ := by rw [V_uniform,smul_smul,div_eq_mul_inv,Complex.ofReal_mul]

def uniformScore (N l : ℕ) (J Jz : ℝ) (q : ℝ) :=
  J / (N:ℝ) * GraphSpin.value N l + (Jz-J) * q^2

theorem test_uniform (f : (system J Jz P).Frame) (l : ℕ) (a : ℝ → ℝ) (i : f.ι) :
    test N l a (coupling (uniform N) J Jz (f.B i)) =
      (uniformScore N l J Jz (charge f i):ℂ) • test N l a (f.B i) := by
  rw [uniform_split,add_apply,smul_apply,smul_apply,charge_square f,map_add,map_smul,
    map_smul,map_smul,←mul_apply_eq_comp,test_casimir,smul_apply,uniformScore]
  push_cast
  module

theorem test_mean (f : (system J Jz P).Frame) (l : ℕ) (a : ℝ → ℝ) (T : Op N) (g : f.ι → ℝ)
    (h : ∀ i, test N l a (T (f.B i)) = (g i:ℂ) • test N l a (f.B i)) :
    mean (test N l a) T =
      ∑ i, a (charge f i) * ‖GraphSpin.P N l (f.B i)‖^2 * g i := by
  rw [Mixed.mean,Ward.trace_basis _ f.B,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp,h,test_apply f,inner_smul_right,inner_smul_right,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,←projection_mass,expval]
  ring

theorem test_comparison (f : (system J Jz P).Frame) (h : Regular P 0) (hn : 0 < N)
    (hJ : 0 ≤ J) (hz : 0 ≤ Jz) (l : ℕ) {a : ℝ → ℝ} (ha : ∀ q, 0 ≤ a q) :
    ∑ i, a (charge f i)*‖GraphSpin.P N l (f.B i)‖^2 *
      (uniformScore N l J Jz (charge f i) - (2*J+Jz)/2) ≤
      ∑ i, a (charge f i)*‖GraphSpin.P N l (f.B i)‖^2 * (-2*f.E i) := by
  have hh := coupling_comparison (test_spatial N l a) (test_nonneg N l ha) h hn hJ hz
  rw [test_mean f l a _ _ (test_uniform f l a),
    test_mean f l a _ (fun i => -2*f.E i) (by
      intro i
      rw [coupling_eq,smul_apply,f.hE,map_smul,map_smul,smul_smul]
      push_cast
      rfl),
    test_mean f l a 1 (fun _ => 1) (by simp)] at hh
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  simp only [mul_one] at hh
  linarith only [hh]


end Squeezing.GraphEnergy.Radial

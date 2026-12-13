module

public import Squeezing.GraphEnergyGaussianBalanceBlock

@[expose] public section

/-!
# Radial operator estimate on the graph

The norm of the radial error acting on an energy eigenvector is needed
when a spin measurement need not preserve the energy. Since the vector
has definite charge, the extra terms reduce to scalar multiples of the
same vector.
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
variable {P : Mat N} {J Jz c : ℝ}


theorem graph_apply (f : (system J Jz P).Frame) (hn : 0 < N) (i : f.ι) (m : ℝ) :
    radial (system J Jz P).A m (f.B i) =
      (step N:ℂ) • Gaussian.radial N m (f.B i) -
      ((step N^2 * Gaussian.charge f i^2 : ℝ):ℂ) • f.B i -
      ((step N^3 * Gaussian.charge f i : ℝ):ℂ) • f.B i := by
  have hq : jz N (f.B i) = (f.charge i:ℂ) • f.B i := f.hq i
  have hv : (step N : ℂ) * ((step N / N : ℝ):ℂ) = ((((N:ℝ)⁻¹)^2:ℝ):ℂ) := by
    rw [←Complex.ofReal_mul,←mul_div_assoc,←sq,step_sq]
    congr 1
    ring
  have hm : ((((N:ℝ)⁻¹)^2:ℝ):ℂ) * (((N:ℝ)^2*m^2:ℝ):ℂ) = ((m^2:ℝ):ℂ) := by
    rw [←Complex.ofReal_mul]
    congr 1
    field_simp
  have hu : step N ^3 * Gaussian.charge f i = ((N:ℝ)⁻¹)^2 * f.charge i := by
    rw [Gaussian.charge,←step_sq]
    ring
  have hw : step N ^2 * Gaussian.charge f i ^2 = ((N:ℝ)⁻¹)^2 * f.charge i^2 := by
    rw [Gaussian.charge,←step_sq]
    ring
  rw [hu,hw,radial,show (system J Jz P).A = Spin.plane N 1 from rfl,plane_product,
    Gaussian.radial,smul_apply,smul_smul,hv,spinError,
    show casimir N = planar N + (jz N)^2 from rfl]
  simp only [smul_apply,sub_apply,add_apply,one_apply_eq_self,sq (jz N),
    mul_apply_eq_comp,hq,map_smul,smul_sub,smul_smul,hm]
  push_cast
  module

theorem norm_triple (x y z : Space N) :
    ‖x-y-z‖^2 ≤ 3*(‖x‖^2+‖y‖^2+‖z‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add_left (norm_sub_le x y) _)) 2).trans
  nlinarith only [sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖x‖-‖z‖),sq_nonneg (‖y‖-‖z‖)]

theorem graph_norm_sq (f : (system J Jz P).Frame) (hn : 0 < N) (i : f.ι) (m : ℝ) :
    ‖radial (system J Jz P).A m (f.B i)‖^2 ≤
      3*step N^2 * (expval ((Gaussian.radial N m)^2) (f.B i) + 2*Gaussian.charge f i^2) := by
  have ht := pow_le_pow_left₀ (mul_nonneg (step_pos hn).le (abs_nonneg _)) (charge_size f hn i) 2
  rw [mul_pow,sq_abs] at ht
  have hv : step N ^ 4 ≤ 1 := pow_le_one₀ (step_pos hn).le (step_le hn)
  rw [graph_apply f hn,hermitian_form_sq (radial_symm N m)]
  apply (norm_triple _ _ _).trans
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,f.B.norm_eq_one,mul_one,
    mul_pow,sq_abs]
  have h₁ : 0 ≤ step N^2 * Gaussian.charge f i^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left ht h₁,mul_le_mul_of_nonneg_left hv h₁,h₁]


end Squeezing.GraphEnergy.Gaussian.Balance

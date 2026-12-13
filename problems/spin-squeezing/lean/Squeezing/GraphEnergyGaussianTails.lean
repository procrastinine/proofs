module

public import Squeezing.GraphEnergyGaussianRadial
public import Squeezing.SpectrumSpin
public import Squeezing.SpectrumSpeed

@[expose] public section

/-!
# Thermal charge tails on the square-root scale

The uniform axial source commutes with the original Hamiltonian. Its
pressure therefore bounds an exponential moment of the squared charge
in the joint charge and energy eigenbasis at the original temperature.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GraphDynamics Layer.Thermal RotationSpectrum

variable {N : ℕ} {P : Mat N} {J Jz β m c z : ℝ}

theorem conserved (J Jz : ℝ) (P : Mat N) : Commute (xxz 0 J Jz P) (jz N) :=
  (Commute.zero_left _).sub_left (HybridQuench.commute_scalar (V_charge _ _) _)

def system (J Jz : ℝ) (P : Mat N) :=
  Spin.raw (xxz 0 J Jz P) (ferro_symm J Jz P) (conserved J Jz P) 1

def charge {w : Magnet N} (b : w.Frame) (i : b.ι) := step N * b.charge i

theorem charge_size (b : (system J Jz P).Frame) (hn : 0 < N) (i : b.ι) :
    step N * |charge b i| ≤ 1/2 := by
  have ht : ‖jz N‖ ≤ (N:ℝ)/2 := by
    rw [←PathQuench.transverse_z]
    exact transverse_norm N 0 1 (by norm_num)
  have hx := (jz N).le_opNorm (b.B i)
  have hh : jz N (b.B i) = (b.charge i:ℂ) • b.B i := b.hq i
  rw [hh,norm_smul,Complex.norm_real,Real.norm_eq_abs,b.B.norm_eq_one,mul_one,mul_one] at hx
  rw [charge,abs_mul,abs_of_pos (step_pos hn),←mul_assoc,←sq]
  linarith only [mul_le_mul_of_nonneg_left (hx.trans ht) (sq_nonneg (step N)),step_normal hn]

theorem axial_cap (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m)
    (h₀ : 0 ≤ z) (ht : z ≤ β*(J-Jz)/2) :
    Capped (((-β:ℝ):ℂ) • xxz 0 J Jz P + (z:ℂ) • ((((N:ℝ)⁻¹:ℝ):ℂ) • (jz N)^2))
      (N*pressure (β*J/2) m + multiplier (β*J/2) (width (β*J/2) c)*rate P) := by
  have h₁ : |(0:ℝ)| ≤ width (β*J/2) c := by rw [abs_zero]; exact (width_pos hm.positive hc).le
  simpa only [Complex.ofReal_zero,zero_scale_op,add_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),
    mul_zero] using perturbed_cap h hg hn hc hβ hj hz hm h₁ h₀ ht

theorem axial_moment (b : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m)
    (h₀ : 0 ≤ z) (ht : z ≤ β*(J-Jz)/2) :
    ∑ i, b.prob β i * Real.exp (z * charge b i ^ 2) ≤
      Real.exp (multiplier (β*J/2) (width (β*J/2) c)*rate P) := by
  let H := xxz 0 J Jz P
  let T := ((-β:ℝ):ℂ) • H + (z:ℂ) • ((((N:ℝ)⁻¹:ℝ):ℂ) • (jz N)^2)
  have hs : T.toLinearMap.IsSymmetric := by
    have hq := (Axial.spin_ladder N).symmetric
    have h₂ : ((jz N)^2).toLinearMap.IsSymmetric := by
      rw [sq]
      exact fun v w => (hq (jz N v) w).trans (hq v (jz N w))
    exact LinearMap.IsSymmetric.add (scalar_symmetric (ferro_symm J Jz P) (-β))
      (scalar_symmetric (scalar_symmetric h₂ _) z)
  have he (i : b.ι) : expval T (b.B i) = -β*b.E i + z * charge b i ^ 2 := by
    have hE : H (b.B i) = (b.E i:ℂ) • b.B i := b.hE i
    have hq : jz N (b.B i) = (b.charge i:ℂ) • b.B i := b.hq i
    apply level_expval _ _ _ (b.B.norm_eq_one i)
    unfold T
    rw [add_apply,smul_apply,hE,smul_apply,smul_apply,sq,
      mul_apply_eq_comp,hq,map_smul,hq,charge,mul_pow,step_sq]
    push_cast
    module
  have he' : ∀ i, H (b.B i) = (b.E i:ℂ) • b.B i := b.hE
  have hp : N*pressure (β*J/2) m ≤ Real.log (b.partition β) := by
    have hl := MeanField.pressure_lower h hm Jz
    rw [ProductEnergy.logZ_eq he'] at hl
    exact hl
  have hu := (axial_cap h hg hn hc hβ hz hj hm h₀ ht).trace hs b.B
  change ∑ i, Real.exp (expval T (b.B i)) ≤ _ at hu
  simp_rw [he,Real.exp_add] at hu
  simp only [Magnet.Frame.prob,div_mul_eq_mul_div,←Finset.sum_div]
  rw [div_le_iff₀ (b.partition_pos β),mul_comm]
  apply hu.trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rwa [←Real.le_log_iff_exp_le (b.partition_pos β)]

end Squeezing.GraphEnergy.Gaussian

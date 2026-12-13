module

public import Squeezing.GraphEnergyGaussianBalancePacketSector

@[expose] public section

/-!
# The raising and lowering products on a joint sector

The squared amplitudes are scalar on each pair of spin and charge
levels. A negative scalar forces the whole sector to be zero.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius
open Finset
open GraphSpin (P P_commute P_idem P_hermitian P_mul casimir_P spin)
namespace Packet

variable {N j k l : ℕ}


theorem coeff_sub (a b : ℂ) (X : Op N) : (a-b) • X = a • X - b • X := sub_smul a b X

theorem coeff_add (a b : ℂ) (X : Op N) : (a+b) • X = a • X + b • X := add_smul a b X

theorem planar_sector (N j l : ℕ) :
    planar N * sector N j l = ((GraphSpin.value N l-site N j^2 : ℝ):ℂ) • sector N j l := by
  have h := casimir_sector N j l
  rw [show casimir N = planar N+(jz N)^2 from rfl,add_mul,sq,mul_assoc,
    charge_sector,GibbsSymmetry.mul_scalar,charge_sector,smul_smul] at h
  rw [Complex.ofReal_sub,Complex.ofReal_pow,sq,coeff_sub]
  exact eq_sub_of_add_eq h

def upper (N j l : ℕ) := ((N:ℝ)⁻¹)^2*(GraphSpin.value N l-site N j*(site N j+1))
def lower (N j l : ℕ) := ((N:ℝ)⁻¹)^2*(GraphSpin.value N l-site N j*(site N j-1))

theorem raise_norm (N j l : ℕ) :
    star (Spin.plane N 1)*Spin.plane N 1*sector N j l =
      (upper N j l : ℂ) • sector N j l := by
  rw [plane_product,GibbsSymmetry.scalar_mul,sub_mul,planar_sector,charge_sector,
    ←coeff_sub,smul_smul,upper,Complex.ofReal_mul,←Complex.ofReal_sub]
  congr 3
  ring

theorem lower_norm (N j l : ℕ) :
    Spin.plane N 1*star (Spin.plane N 1)*sector N j l =
      (lower N j l : ℂ) • sector N j l := by
  have he : Spin.plane N 1*star (Spin.plane N 1)-star (Spin.plane N 1)*Spin.plane N 1 =
      ((((N:ℝ)⁻¹)^2:ℝ):ℂ) • (jz N+jz N) := by
    rw [Spin.bracket,one_mul,Complex.ofReal_pow,Complex.ofReal_inv]
  rw [sub_eq_iff_eq_add.mp he,add_mul,raise_norm,GibbsSymmetry.scalar_mul,add_mul,
    charge_sector,←coeff_add,smul_smul,←coeff_add,←Complex.ofReal_add,←Complex.ofReal_mul,
    ←Complex.ofReal_add]
  congr 2
  unfold lower upper
  ring

theorem lower_next (N j l : ℕ) : lower N (j+1) l = upper N j l := by
  rw [lower,upper,site_next]
  ring

theorem support_nonnegative {A B : Op N} {r : ℝ} (hr : star A*A*B = (r:ℂ) • B)
    (h : B ≠ 0) : 0 ≤ r := by
  by_contra! hr'
  obtain ⟨v,hv⟩ : ∃ v, B v ≠ 0 := by
    by_contra! hh
    exact h (ContinuousLinearMap.ext fun v => hh v)
  have he : expval (star A*A) (B v) = r * ‖B v‖^2 := by
    rw [expval,←mul_apply_eq_comp,hr,smul_apply,inner_smul_right,
      inner_self_eq_norm_sq_to_K,Complex.re_ofReal_mul]
    change r*((‖B v‖:ℂ)^2).re = _
    rw [←Complex.ofReal_pow,Complex.ofReal_re]
  rw [Magnet.expval_sq] at he
  exact (mul_neg_of_neg_of_pos hr' (sq_pos_of_pos (norm_pos_iff.mpr hv))).not_ge
    (he ▸ sq_nonneg _)


theorem sector_valid (hn : 0 < N) (h : sector N j l ≠ 0) :
    |site N j| ≤ spin N l := by
  have hl : 2*l ≤ N := by
    by_contra! hu
    exact h (by rw [sector,GraphSpin.P_zero hu,mul_zero])
  have h₀ := GraphSpin.spin_nonneg hl
  have h₁ := support_nonnegative (raise_norm N j l) h
  have h₂ := support_nonnegative (A:=star (Spin.plane N 1))
    (by rw [star_star,lower_norm] : star (star (Spin.plane N 1))*star (Spin.plane N 1)*
      sector N j l = (lower N j l:ℂ) • sector N j l) h
  have hN : 0 < ((N:ℝ)⁻¹)^2 := by positivity
  unfold upper GraphSpin.value at h₁
  unfold lower GraphSpin.value at h₂
  have h₃ := nonneg_of_mul_nonneg_right h₁ hN
  have h₄ := nonneg_of_mul_nonneg_right h₂ hN
  rw [abs_le]
  constructor
  · by_contra! hh
    nlinarith only [h₄,mul_pos (sub_pos.mpr hh) (by linarith only [hh,h₀] :
      0 < spin N l-site N j+1)]
  by_contra! hh
  nlinarith only [h₃,mul_pos (sub_pos.mpr hh) (by linarith only [hh,h₀] :
    0 < spin N l+site N j+1)]

theorem sector_zero (hn : 0 < N) (h : spin N l < |site N j|) :
    sector N j l = 0 := by
  by_contra hh
  exact h.not_ge (sector_valid hn hh)

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance

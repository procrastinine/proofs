module

public import Squeezing.GraphEnergyRadialOrderedTorque

@[expose] public section

/-!
# A weighted excitation estimate from the exchange energy and its uniform part
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField Sharp
open HybridGibbs Mixed MixedNoise Velocity.Pointer ProductEnergy GraphDynamics
open Layer.Thermal (pressure Ordered)
variable {P : Mat N} {A : Single} {u v c m J Jz β t : ℝ}

open Gaussian (step step_pos)
variable {C K τ W R : ℝ}

open Gaussian (step_normal step_sq step_le)
open DiffuseSpin (stability phase_size tiltCost tiltCost_pos)
variable {a b e w r z q s κ ξ D : ℝ}

variable {B : OrthonormalBasis ι ℂ (Space N)} {g : ι → ℝ}

open Gaussian (charge system)
open RotationSpectrum (Magnet)

variable {f : (system J Jz P).Frame}

open Gaussian (row charge_size row_error_sq radial radial_symm)

theorem radial_action (f : (system J Jz P).Frame) (hn : 0 < N) (hβ : 0 < β) (hJ : 0 < J)
    (m : ℝ) (i : f.ι) :
    radial N m (f.B i) = (energy f β J m i:ℂ) • f.B i -
      ((step N/J:ℝ):ℂ) • difference P J Jz (f.B i) := by
  have he : energy f β J m i = (step N/J)*(-2*f.E i) - (step N/N)*(N^2*m^2) := by
    rw [energy,point_eq hn,score]
    have hN : (0:ℝ) < N := by exact_mod_cast hn
    field_simp
  have hu : ((step N/J:ℝ):ℂ) * ((J:ℂ) * (((N:ℝ)⁻¹:ℝ):ℂ)) = ((step N/N:ℝ):ℂ) := by
    rw [←Complex.ofReal_mul,←Complex.ofReal_mul]
    congr 1
    rw [←mul_assoc,div_mul_cancel₀ _ hJ.ne',div_eq_mul_inv]
  rw [radial,spinError,difference,coupling_eq,V_uniform,smul_apply,sub_apply,smul_apply,
    one_apply_eq_self,sub_apply,smul_apply,f.hE i,smul_apply,smul_apply,
    smul_sub ((step N/J:ℝ):ℂ),smul_smul (J:ℂ),smul_smul ((step N/J:ℝ):ℂ) (_*_),
    hu,he,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_ofNat]
  module

theorem radial_energy_sq (f : (system J Jz P).Frame) (hn : 0 < N) (hβ : 0 < β) (hJ : 0 < J)
    (m : ℝ) (i : f.ι) :
    expval ((radial N m)^2) (f.B i) ≤
      2 * energy f β J m i ^ 2 + 2 * (step N/J)^2 * ‖difference P J Jz (f.B i)‖^2 := by
  rw [hermitian_form_sq (radial_symm N m),radial_action f hn hβ hJ]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  rw [norm_smul,norm_smul,f.B.norm_eq_one,mul_one,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs]
  have hs (x y : ℝ) : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by linarith only [sq_nonneg (x-y)]
  refine (hs _ _).trans_eq ?_
  rw [sq_abs,mul_pow,sq_abs,mul_assoc]

theorem mass_scalar (hy : 0 < a) (ha : a ≤ 1) (hq : a*|q| ≤ 1/2)
    (hr : r^2 ≤ 3*a^2 * (e + 2*q^2))
    (he : e ≤ 2*z^2 + 2*(a/J)^2 * D^2) :
    (1+q^2)*r^2 ≤ 12*a^2*(1+z^4+q^4) + 12*(a/J)^2*D^2 := by
  have h₁ : (1+q^2)*a^2 ≤ 2 := by
    have hh := pow_le_pow_left₀ (mul_nonneg hy.le (abs_nonneg _)) hq 2
    rw [mul_pow,sq_abs] at hh
    linarith only [hh,pow_le_one₀ hy.le ha (n:=2)]
  have h₂ : (1+q^2)*(z^2+q^2) ≤ 2*(1+z^4+q^4) := by
    linarith only [sq_nonneg (q^2-z^2),sq_nonneg (1-q^2),sq_nonneg (1-z^2),sq_nonneg (z^2)]
  have h₃ := mul_le_mul_of_nonneg_left he (show 0 ≤ (1+q^2)*a^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (a/J)^2*D^2 by positivity)
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left h₂ (sq_nonneg a),
    mul_le_mul_of_nonneg_left hr (show 0 ≤ 1+q^2 by positivity)]

def diffPrice (J Jz β c : ℝ) := (2*J+Jz)*axisPrice J Jz β c + (J-Jz)

def massPrice (J Jz β c : ℝ) := 36+12*(diffPrice J Jz β c/J)^2

namespace GibbsWindow
variable (h : GibbsWindow f β m c τ K t)
include h

theorem pos : 0 < J := h.longitudinal.trans_lt h.stronger

theorem rate_sq : windowRate K c τ t ≤ windowRate K c τ t ^ 2 := by
  rw [sq]
  exact le_mul_of_one_le_right h.rate_pos.le h.one

theorem difference_bound :
    rms (base (xxz 0 J Jz P) β) (difference P J Jz) ≤
      diffPrice J Jz β c * windowRate K c τ t := by
  have hd := (Thermal.gibbs_density (ferro_symm J Jz P) β).positive
  have ha := h.component_bound x_axis
  have hb := h.component_bound y_axis
  have hv := h.component_bound z_axis
  have hq : rms (base (xxz 0 J Jz P) β) (component Z (uniform N)) ≤ windowRate K c τ t := by
    apply (sq_le_sq₀ Ward.prepared_nonneg h.rate_pos.le).mp
    rw [charge_rms_sq f]
    exact h.charge_fourth.trans h.rate_sq
  rw [difference_split]
  refine (Ward.prepared_sub hd).trans ((add_le_add_left (Ward.prepared_add hd) _).trans ?_)
  simp only [Ward.prepared_smul hd,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.pos,
    abs_of_nonneg h.longitudinal,abs_of_pos (sub_pos.mpr h.stronger)]
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ((Ward.prepared_add hd).trans (add_le_add ha hb)) h.pos.le)
    (mul_le_mul_of_nonneg_left hv h.longitudinal))
    (mul_le_mul_of_nonneg_left hq (sub_pos.mpr h.stronger).le)).trans_eq ?_
  rw [diffPrice]
  ring

theorem weighted_row (i : f.ι) :
    (1+charge f i ^ 2)*(Gaussian.row f i-m^2)^2 ≤
      12*step N^2*(1+energy f β J m i ^ 4+charge f i ^ 4) +
        12*(step N/J)^2*‖difference P J Jz (f.B i)‖^2 :=
  mass_scalar (step_pos h.size) (step_le h.size) (charge_size f h.size i)
    (row_error_sq f h.size i m) (radial_energy_sq f h.size h.inverse h.pos m i)

theorem mass_bound :
    Gaussian.errorMass f β m ≤ massPrice J Jz β c * (step N*windowRate K c τ t)^2 := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h.weighted_row i) (f.prob_pos β i).le
  have hrow (x y w z : ℝ) :
      x*(12*step N^2*(1+y^4+w^4) + 12*(step N/J)^2*z^2) =
        12*step N^2*(x+x*y^4+x*w^4) + 12*(step N/J)^2*(x*z^2) := by ring
  simp only [hrow,Finset.sum_add_distrib,←Finset.mul_sum,f.prob_sum,←rms_diagonal] at hh
  have hm := add_le_add (add_le_add (h.one.trans h.rate_sq) (h.energy_fourth.trans h.rate_sq))
    (h.charge_fourth.trans h.rate_sq)
  have hd := pow_le_pow_left₀ Ward.prepared_nonneg h.difference_bound 2
  refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
    (mul_le_mul_of_nonneg_left hd (by positivity))).trans_eq ?_)
  rw [massPrice]
  ring


end GibbsWindow

end Squeezing.GraphEnergy.Radial

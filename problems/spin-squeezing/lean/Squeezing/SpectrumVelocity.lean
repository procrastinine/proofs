module

public import Squeezing.SpectrumMoments
public import Squeezing.MixedStationary
public import Squeezing.ChargeWave

@[expose] public section

/-!
# Thermal mean square displacement for the exact quantum dynamics
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open ChainOperators GuardHilbert Conjecture HybridGibbs
open scoped InnerProductSpace
variable {N : ℕ} {r ε β : ℝ}

namespace Magnet

variable (m : Magnet N)

open Squeezing.Mixed Squeezing.ChargeWave

def evolved (t : ℝ) := star (propagator m.H t) * m.A * propagator m.H t
def changeAt (t : ℝ) := m.evolved t - m.A
def travel (β t : ℝ) := gibbs m.H (star (m.changeAt t)*m.changeAt t) β

theorem chord_square (u z : ℝ) :
    ‖phase (u*z)-1‖^2 = u^2*(z^2*Real.sinc (u*z/2)^2) := by
  rw [phase,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,sq_abs]
  by_cases h : u*z/2 = 0
  · rw [h,Real.sin_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    rw [div_eq_zero_iff] at h
    rcases h with hh|hh
    · rcases mul_eq_zero.mp hh with h|h <;> simp [h]
    · norm_num at hh
  rw [Real.sinc_of_ne_zero h]
  have h' := (div_ne_zero_iff.mp h).1
  obtain ⟨hu,hz⟩ := mul_ne_zero_iff.mp h'
  field_simp

namespace Frame

variable {m} (b : m.Frame)

theorem propagate (i : b.ι) (t : ℝ) :
    propagator m.H t (b.B i) = phase (-t*b.E i) • b.B i := by
  apply exp_eigen
  change (-Complex.I*(t:ℂ)) • m.H (b.B i) = _
  rw [b.hE,smul_smul]
  congr 1
  push_cast
  ring

theorem evolved_entry (i j : b.ι) (t : ℝ) :
    b.entry (m.evolved t) i j = phase (t*(b.E j-b.E i))*b.entry m.A i j := by
  change ⟪b.B j,star (propagator m.H t) (m.A (propagator m.H t (b.B i)))⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    b.propagate,b.propagate,map_smul,inner_smul_left,inner_smul_right,←mul_assoc]
  have h : (starRingEnd ℂ) (phase (-t*b.E j)) = phase (t*b.E j) := by
    rw [phase,phase,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
    push_cast
    congr 1
    ring
  rw [h,←phase_add,show t*b.E j + -t*b.E i = t*(b.E j - b.E i) by ring]
  rfl

theorem change_entry (i j : b.ι) (t : ℝ) :
    b.entry (m.changeAt t) i j = (phase (t*(b.E j-b.E i))-1)*b.entry m.A i j := by
  rw [changeAt,entry,sub_apply,inner_sub_right]
  change b.entry (m.evolved t) i j-b.entry m.A i j = _
  rw [b.evolved_entry,sub_mul,one_mul]

variable (hβ : 0 < β) (hr : 0 < r) (he : 0 < ε)

theorem displacement (u : ℝ) :
    r*m.travel β (u*(β/(r*ε))) = u^2*(b.data hβ hr he).law.power u := by
  rw [travel,b.forward,Law.power,Gibbs.average,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let z := β/(r*ε)*(b.E j-b.E i)
  change r*(b.prob β i*‖b.entry (m.changeAt _) i j‖^2) =
    u^2*(r*b.prob β i*‖b.entry m.A i j‖^2*(z^2*Real.sinc (u*z/2)^2))
  rw [b.change_entry,norm_mul,mul_pow,show u*(β/(r*ε))*(b.E j-b.E i) = u*z by
    unfold z; ring,chord_square]
  ring

theorem power {u : ℝ} (hu : 0 < u) :
    (b.data hβ hr he).law.power u = r*m.travel β (u*(β/(r*ε))) / u^2 := by
  rw [b.displacement hβ hr he,mul_div_cancel_left₀ _ (by positivity)]

end Frame

end Magnet

end Squeezing.RotationSpectrum

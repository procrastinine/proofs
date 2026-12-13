module

public import Squeezing.SpinWaveReading

@[expose] public section

/-!
# From the Hamiltonian wave to two-sided cost bounds for the measured spin
-/

noncomputable section
namespace Squeezing.SpinWave
open Filter Real RotationSpectrum
open scoped Topology
open WaveLocalization WaveLocalization.Pair
open scoped InnerProductSpace
variable {ι ι' : Type} [Fintype ι] [Fintype ι']
variable {C L : Operator ι} {K γ m q t : ℝ}

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {Y : F} {e : Vectors ι}

namespace Modes
variable (D : Modes ι' C L K) (I : Input ι F)

/-- Every cost witness has to pay for the residual spatial modes. -/
theorem necessary (he : ‖e‖ = 1) (hl : L e = 0) (ht : 1 ≤ t)
    (hm : m ≤ 1) (hr : ‖Y - I.linear C L e t‖ ≤ 1/2)
    (ha : Axis Y (I.Z e) m q) :
    scale t (remaining (D.tilt e) D.ω t) ≤ 16*(K^2)^6*q := by
  rw [←D.residual_norm]
  apply (D.plane I he hl t hr).necessary (γ:=D.speed e) ht (D.speed_bounds he).2
    ((D.residual_bound he t).trans (le_self_pow₀ D.large (by decide))) hm
  rw [D.form I hl,compose_apply,S_b]
  exact ha

/-- A single spin tilt chosen from static data suffices. The error
refers to the unoptimized transverse reading in input noise units. -/
theorem attainable (he : ‖e‖ = 1) (hl : L e = 0) (ht : 1 ≤ t)
    (hm : 1 ≤ m*K^2) (hr : ‖Y - I.linear C L e t‖ ≤ 1/2) :
    Axis Y (I.Z e) m (8*(K^2)^6*scale t (remaining (D.tilt e) D.ω t)) := by
  have ha := (D.plane I he hl t hr).attainable ht (D.speed_bounds he).1 hm
  rwa [D.form I hl,compose_apply,S_b,D.residual_norm] at ha

theorem dual_residual (e : Vectors ι) :
    D.T (D.tilt e) = e - D.speed e • D.T (D.b e) ∧ C (D.T (D.b e)) = e := by
  rw [tilt,map_sub,map_smul,T_a,D.axial,S_b]
  exact ⟨rfl,rfl⟩

include D in
/-- A uniform static tilt implies the inverse square law at all
admissible times. -/
theorem uniform (he : ‖e‖ = 1) (hl : L e = 0) (ht : 1 ≤ t)
    (hc : C e = γ • e) (hm : 1 ≤ m*K^2) (hr : ‖Y - I.linear C L e t‖ ≤ 1/2) :
    Axis Y (I.Z e) m (8*(K^2)^6/t^2) := by
  have h1 : D.a e = γ • D.b e := by
    apply D.S.injective
    rw [map_smul,S_b,←D.axial,T_a,hc]
  have h2 : D.speed e = γ := by
    have hb := D.b_pos he
    have ha := D.ab he
    rw [h1,real_inner_smul_left,real_inner_self_eq_norm_sq] at ha
    rw [speed,←one_div,div_eq_iff (by positivity),ha]
  have h3 : D.tilt e = 0 := by rw [tilt,h1,h2,sub_self]
  have h4 := D.attainable I he hl ht hm hr
  rw [←D.residual_norm,residual,h3,map_zero,norm_zero,scale] at h4
  simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    add_zero,mul_one_div] using h4

end Modes

end Squeezing.SpinWave

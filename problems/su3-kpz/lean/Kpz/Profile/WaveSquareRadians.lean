module

public import Kpz.Profile.WaveSquareKernels
public import Kpz.Profile.WaveSquareRestriction

/-!
# Recovering the angular energy of a difference kernel

A turn of the circle starts at angle −π. Changing variables in both
coordinates converts the probability normalization of the Fourier basis
into the Lebesgue normalization of the angular estimates.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def phase (t : ℝ) : Point := ((t / (2*π) + 1/2 : ℝ) : Point)

lemma phase_continuous : Continuous phase :=
  (AddCircle.continuous_mk' 1).comp (by fun_prop)

lemma mode_phase (t : ℝ) : mode 1 (phase t) = spectral 1 t := by
  unfold phase mode spectral
  rw [fourier_coe_apply]
  push_cast
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [show 2*(π:ℂ)*Complex.I*1*((t:ℂ)/(2*π)+1/2)/1 =
       π * Complex.I + Complex.I * 1 * t by field_simp; ring,
    Complex.exp_add,Complex.exp_pi_mul_I,neg_one_mul]

lemma full_turn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Point → E) (x : ℝ) :
    (∫ t in Ioc (-π) π, f (phase (x+t))) = (2*π) • ∫ z, f z ∂law := by
  have hp : 2*π ≠ (0:ℝ) := by positivity
  have h := intervalIntegral.integral_comp_div_add (a := -π) (b := π)
    (fun t : ℝ => f (t:Point)) hp (x/(2*π)+1/2)
  rw [show -π / (2*π) + (x/(2*π)+1/2) = x/(2*π) by field_simp; ring,
    show π / (2*π) + (x/(2*π)+1/2) = x/(2*π)+1 by field_simp; ring,
    AddCircle.intervalIntegral_preimage] at h
  rw [← intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
    AddCircle.integral_haarAddCircle,inv_one,one_smul,← h]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [phase]
  rw [show (x+t)/(2*π)+1/2 = t/(2*π)+(x/(2*π)+1/2) by ring]

lemma turn (f : Point → ℝ) :
    (∫ t in Ioc (-π) π, f (phase t)) = 2*π*∫ x, f x ∂law := by
  simpa using full_turn f 0

def radians (c : Kernels) (p : ℝ × ℝ) : ℂ := c (phase p.1,phase p.2)

lemma continuous_radians (c : Kernels) : Continuous (radians c) :=
  c.continuous.comp ((phase_continuous.comp continuous_fst).prodMk
    (phase_continuous.comp continuous_snd))

lemma angular_norm (c : Kernels) :
    (∫ s in Ioc (-π) π, ∫ t in Ioc (-π) π, ‖radians c (s,t)‖^2) =
      (2*π)^2 * ‖Kernels.lift c‖^2 := by
  have h (s : ℝ) : (∫ t in Ioc (-π) π, ‖radians c (s,t)‖^2) =
      2*π*∫ y, ‖c (phase s,y)‖^2 ∂law :=
    turn (fun y => ‖c (phase s,y)‖^2)
  simp_rw [h]
  rw [integral_const_mul,turn (fun x => ∫ y, ‖c (x,y)‖^2 ∂law),Kernels.lift_norm]
  ring

lemma angular_energy (c : Kernels) :
    Box.energy (radians c) π = (2*π*‖Kernels.lift c‖)^2 := by
  have hi : IntegrableOn (fun p => ‖radians c p‖^2) (Ioc (-π) π ×ˢ Ioc (-π) π)
      (volume.prod volume) :=
    (((continuous_radians c).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [Box.energy,setIntegral_prod _ hi,angular_norm,mul_pow (2*π)]

theorem difference {m g : ℂ × ℂ → ℂ} {c d : Kernels}
    (hc : ∀ x y, (mode 1 y - mode 1 x) * c (x,y) =
      2 * mode 1 y * (m (mode 1 x,mode 1 y) - 1))
    (hd : ∀ x y, (mode 1 y - mode 1 x) * d (x,y) =
      2 * mode 1 y * (g (mode 1 x,mode 1 y) - 1)) :
    Spectrum (m-g) (radians (c-d)) ‖Kernels.lift (c-d)‖ := by
  refine ⟨continuous_radians _, (angular_energy _).le, ?_⟩
  intro a b
  simp only [radians,ContinuousMap.sub_apply,coordinates,Pi.sub_apply,← mode_phase]
  rw [mul_sub (mode 1 (phase b) - mode 1 (phase a)),hc,hd]
  ring

end Kpz.Profile.UniformColour.Certificate.Square.Circle



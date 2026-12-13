module

public import Quench.Protocol.ReadingBound

/-!
# Stability of overlaps and distances

The common free generator cancels from a derivative. Integrating
the mixed estimate bounds the change of overlap by the duration
times the field difference. Unitarity turns this into an additive
bound for the squared distance, suitable for taking many steps.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {H J : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {T S : H →ₗ[ℂ] H} {ρ : Density H}
    {D C b R : ℝ} {v w : Columns J H}

theorem mixedScale_nonnegative (hd : 0 ≤ D) (b : ℝ) : 0 ≤ mixedScale D b := by
  unfold mixedScale
  positivity

theorem pulseCap_nonnegative (hd : 0 ≤ D) (hc : 0 ≤ C) (b : ℝ) : 0 ≤ pulseCap D C b := by
  exact le_max_of_le_left (by positivity)

theorem ReadingBound.overlap (h : ReadingBound ρ T C b) (k : ReadingBound ρ S C b)
    (hd : ReadingBound ρ (S-T) R b) (hv : BoundedState ρ D v) (hw : BoundedState ρ D w)
    (t : ℝ) :
    ‖⟪pulse ρ h.symmetry t v,pulse ρ k.symmetry t w⟫_ℂ - ⟪v,w⟫_ℂ‖ ≤
      R * mixedScale (pulseCap D C b) b * |t| := by
  have he := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (pulse_overlap_deriv ρ h.symmetry k.symmetry s v w).hasDerivWithinAt)
    (C := R * mixedScale (pulseCap D C b) b)
    (fun s _ => by
      rw [norm_mul,norm_neg,norm_I,one_mul]
      exact hd.mixed (h.pulse_bound hv s) (k.pulse_bound hw s))
    (mem_univ 0) (mem_univ t)
  simpa only [pulse_zero,sub_zero,Real.norm_eq_abs] using he

theorem ReadingBound.distance_sq (h : ReadingBound ρ T C b) (k : ReadingBound ρ S C b)
    (hd : ReadingBound ρ (S-T) R b) (hv : BoundedState ρ D v) (hw : BoundedState ρ D w)
    (t : ℝ) :
    ‖pulse ρ h.symmetry t v - pulse ρ k.symmetry t w‖^2 ≤
      ‖v-w‖^2 + 2 * (R * mixedScale (pulseCap D C b) b * |t|) := by
  have he := h.overlap k hd hv hw t
  have hr := (Complex.re_le_norm _).trans ((norm_sub_rev _ _).trans_le he)
  rw [sub_re] at hr
  rw [norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map,RCLike.re_to_complex,RCLike.re_to_complex]
  linarith

def displacementScale (D C b : ℝ) := 2 * (C * mixedScale (pulseCap D C b) b)

theorem displacementScale_nonnegative (hd : 0 ≤ D) (hc : 0 ≤ C) (b : ℝ) :
    0 ≤ displacementScale D C b :=
  mul_nonneg (by norm_num) (mul_nonneg hc (mixedScale_nonnegative (pulseCap_nonnegative hd hc _) _))

theorem ReadingBound.displacement (h : ReadingBound ρ T C b) (hv : BoundedState ρ D v)
    (t : ℝ) :
    ‖pulse ρ h.symmetry t v - pulse ρ h.free.symmetry t v‖^2 ≤ displacementScale D C b * |t| := by
  have hk : ReadingBound ρ (T-0) C b := by simpa using h
  rw [norm_sub_rev,displacementScale,mul_assoc 2]
  simpa using h.free.distance_sq h hk hv hv t

end Quench.Protocol
end

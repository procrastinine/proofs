module

public import Quench.Protocol.Trajectory

/-!
# The response to a change of state

A small squared distance between bounded states gives an error
of order one half minus the moment exponent in every detector.
This applies to both the integrated drive distance and the
displacement obtained by changing a pulse at each switch.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {H J : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {T : H →ₗ[ℂ] H} {ρ : Density H}
    {x v w : Columns J H} {C D b M r : ℝ}

def detector (T : H →ₗ[ℂ] H) (v : Columns J H) := ⟪v,leftAction J T v⟫_ℂ

def detectorScale (D C b M : ℝ) := 2 * (C * mixedScale D b) * (Real.sqrt M) ^ (1-2*b)

theorem ReadingBound.cross (h : ReadingBound ρ T C b) (hx : BoundedState ρ D x)
    (hv : BoundedState ρ D v) (hw : BoundedState ρ D w) :
    ‖⟪x,leftAction J T (v-w)⟫_ℂ‖ ≤ C * mixedScale D b * ‖v-w‖^(1-2*b) := by
  have hp := h.nonnegative
  have hd := hx.nonnegative h.faithful
  have he := h.estimate.coherent h.nonnegative h.exponent h.faithful hx.1.le hw.1.le hv.1.le
    hx.2 hw.2 hv.2
  rw [mixedScale,← mul_assoc C]
  exact he.cross (by positivity) (by linarith [h.threshold]) hx.1.le
    ((norm_sub_le _ _).trans (by rw [hv.1,hw.1]; norm_num))

theorem ReadingBound.detector_change (h : ReadingBound ρ T C b)
    (hv : BoundedState ρ D v) (hw : BoundedState ρ D w) :
    ‖detector T v - detector T w‖ ≤ 2 * (C * mixedScale D b) * ‖v-w‖^(1-2*b) := by
  have he := h.cross hv hv hw
  have hf := h.cross hw hv hw
  rw [map_sub,inner_sub_right] at he
  have hs := leftAction_symmetric J h.symmetry
  rw [← hs,norm_inner_symm,inner_sub_left] at hf
  unfold detector
  apply (norm_sub_le_norm_sub_add_norm_sub _ ⟪v,leftAction J T w⟫_ℂ _).trans
  exact (add_le_add he hf).trans_eq (by ring)

theorem ReadingBound.detector_error (h : ReadingBound ρ T C b)
    (hv : BoundedState ρ D v) (hw : BoundedState ρ D w)
    (hm : 0 ≤ M) (hr : 0 ≤ r) (hd : ‖v-w‖^2 ≤ M*r) :
    ‖detector T v - detector T w‖ ≤ detectorScale D C b M * r^((1-2*b)/2) := by
  have hq : 0 < 1-2*b := by linarith [h.threshold]
  have hh := Real.le_sqrt_of_sq_le hd
  have hk := mixedScale_nonnegative (hv.nonnegative h.faithful) b
  have hc := h.nonnegative
  rw [Real.sqrt_mul hm] at hh
  rw [detectorScale,Real.rpow_div_two_eq_sqrt _ hr,mul_assoc _ ((Real.sqrt M)^_),
    ← Real.mul_rpow (Real.sqrt_nonneg M) (Real.sqrt_nonneg r)]
  exact (h.detector_change hv hw).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hh hq.le) (by positivity))

end Quench.Protocol
end

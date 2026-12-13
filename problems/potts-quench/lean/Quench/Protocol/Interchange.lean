module

public import Quench.Protocol.Train

/-!
# Changing the field of an inserted pulse

The comparison of two incoming states with different generators
also controls a change of field on just one side of the overlap.
Evolve the other incoming vector backwards through the old field
for the inserted duration. The squared distance then increases
only by the duration times the change in field.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {κ : Type*} [Fintype κ] {K : κ → ℝ} {b R D : ℝ}

def stepScale (K : κ → ℝ) (b R D : ℝ) :=
  2 * (∑ j, K j) * mixedScale (pulseCap D ((∑ j, K j)*R) b) b

def switchCap (K : κ → ℝ) (b R D : ℝ) :=
  max D (pulseCap D ((∑ j, K j)*R) b)

def switchScale (K : κ → ℝ) (b R D : ℝ) :=
  stepScale K b R (switchCap K b R D)

variable {H J : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : Density H} {v w : Columns J H}
    {X : κ → H →ₗ[ℂ] H} (hX : ∀ j, (X j).IsSymmetric)
    {a d : κ → ℝ}

omit [Fintype J] [FiniteDimensional ℂ H] in
include hX in
theorem SourceBound.strength (h : SourceBound ρ X K b) (ha : ‖a‖ ≤ R) :
    ReadingBound ρ (Quench.Protocol.field X a) ((∑ j, K j)*R) b :=
  (h.field hX a).mono (mul_le_mul_of_nonneg_left ha h.total_nonnegative)

omit [Fintype J] [FiniteDimensional ℂ H] in
theorem SourceBound.stepScale_nonnegative (h : SourceBound ρ X K b)
    (hr : 0 ≤ R) (hd : 0 ≤ D) : 0 ≤ stepScale K b R D :=
  mul_nonneg (mul_nonneg (by norm_num) h.total_nonnegative)
    (mixedScale_nonnegative (pulseCap_nonnegative hd (mul_nonneg h.total_nonnegative hr) b) b)

omit [Fintype J] [FiniteDimensional ℂ H] in
theorem SourceBound.switchScale_nonnegative (h : SourceBound ρ X K b)
    (hr : 0 ≤ R) (hd : 0 ≤ D) : 0 ≤ switchScale K b R D :=
  h.stepScale_nonnegative hr (le_max_of_le_left hd)

theorem control_step (h : SourceBound ρ X K b) (ha : ‖a‖ ≤ R) (hd : ‖d‖ ≤ R)
    (hv : BoundedState ρ D v) (hw : BoundedState ρ D w) (s : ℝ) :
    ‖pulse ρ (field_symmetric hX a) s v - pulse ρ (field_symmetric hX d) s w‖^2 ≤
      ‖v-w‖^2 + stepScale K b R D * |s| * ‖a-d‖ := by
  have hh := h.field hX (d-a)
  rw [field_sub,norm_sub_rev] at hh
  apply ((h.strength hX ha).distance_sq (h.strength hX hd) hh hv hw s).trans_eq
  unfold stepScale
  ring

theorem control_change (h : SourceBound ρ X K b) (ha : ‖a‖ ≤ R) (hd : ‖d‖ ≤ R)
    (hv : BoundedState ρ D v) (hw : BoundedState ρ D w) (s : ℝ) :
    ‖pulse ρ (field_symmetric hX a) s v - w‖^2 ≤
      ‖pulse ρ (field_symmetric hX d) s v - w‖^2 + switchScale K b R D * |s| * ‖a-d‖ := by
  have hu : BoundedState ρ (switchCap K b R D) (pulse ρ (field_symmetric hX d) (-s) w) :=
    ((h.strength hX hd).pulse_bound hw (-s)).mono (le_max_right _ _)
  have he := control_step hX h ha hd (hv.mono (le_max_left _ _)) hu s
  have hf : pulse ρ (field_symmetric hX d) s (pulse ρ (field_symmetric hX d) (-s) w) = w := by
    rw [← pulse_add,add_neg_cancel,pulse_zero]
  rw [hf,← (pulse ρ (field_symmetric hX d) s).norm_map (v - _),map_sub,hf] at he
  exact he

theorem control_interchange (h : SourceBound ρ X K b) (ha : ‖a‖ ≤ R) (hd : ‖d‖ ≤ R)
    (hv : BoundedState ρ D v) (hw : BoundedState ρ D w) (s t : ℝ) :
    ‖pulse ρ (field_symmetric hX a) s (pulse ρ (field_symmetric hX a) t v) -
        pulse ρ (field_symmetric hX a) t w‖^2 ≤
      ‖pulse ρ (field_symmetric hX d) s v - w‖^2 + switchScale K b R D * |s| * ‖a-d‖ := by
  rw [← pulse_add,add_comm s t,pulse_add,← map_sub,LinearIsometryEquiv.norm_map]
  exact control_change hX h ha hd hv hw s

end Quench.Protocol
end

module

public import Quench.Three.Fusion.FusedLimit
public import Quench.Three.Fusion.Primitive

/-!
# The flux through a fixed segment in the scaling limit

The drive derivative grows linearly with the circumference. Its
partner is the logarithm of the physical row, which decays at the
inverse rate. Their product has a locally uniform limit, including
the two endpoints of the contour.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex Contour Inversion MeasureTheory

variable {ι : Type*} {β : Bulk ell} {l : Filter ι} {N : ι → ℕ}
  {L : ∀ i, Level (N i)} {Y : ι → ℝ} {T : ι → ℂ} {t c : ℂ} {r p : ℝ}

theorem segment_upper (ht : t ∈ fullSegment I) : 0 < t.im := by rw [segment_im ht]; norm_num

theorem physical_flux (h : Scaling β l L r p) (ht : t ∈ halfSegment I)
    (hT : Tendsto T l (𝓝[halfSegment I] t)) :
    Tendsto (fun i => Frame.skew ((L i).centre β).u ((L i).centre β).b (T i)) l
      (𝓝 (waveFlux (forwardCoeff r p) (backwardCoeff r p) t)) := by
  have ht₀ := half_sub _ ht
  have ht₁ := half_shift ht
  have hd := (driveSlope_diff (segment_upper ht₀)).continuousAt.tendsto.comp
    (hT.mono_right nhdsWithin_le_nhds)
  have hd' := (driveSlope_diff (segment_upper ht₁)).continuousAt.tendsto.comp
    ((half_move hT).mono_right nhdsWithin_le_nhds)
  have hb := h.B_log ht₀ (half_inside hT)
  have hb' := h.B_log ht₁ (half_move hT)
  rw [← waveFlux_formula _ _ (segment_upper ht₀),← harmonic_mode,← harmonic_mode]
  refine ((hb.mul hd').sub (hd.mul hb')).congr' ?_
  filter_upwards [hT.eventually self_mem_nhdsWithin] with i hi
  simp only [Function.comp_apply,Frame.skew,Level.centre,
    driveLog_deriv _ (segment_upper (half_sub _ hi)),
    driveLog_deriv _ (segment_upper (half_shift hi)),driveSlope]
  ring

theorem half_interval {x : ℝ} (hx : x ∈ Set.uIcc (-(1/2)) 0) :
    (x:ℂ)+I ∈ halfSegment I := by
  rw [Set.uIcc_of_le (by norm_num)] at hx
  simp [halfSegment,HarmonicBox.box,-one_div,hx.1,hx.2]

theorem Frame.Along.flux_integrable {n : ℕ} {D : Frame} {M : Level n}
    (h : D.Along M β I) :
    IntervalIntegrable (fun x : ℝ => D.flux (x+I)) volume (-(1/2)) 0 := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hh := half_interval hx
  have hd := (h.reads _ (half_sub _ hh)).flux_diff (h.reads _ (half_shift hh))
  exact (hd.continuousAt.comp (f := fun x : ℝ => (x:ℂ)+I) (by fun_prop)).continuousWithinAt

namespace Limits

variable [l.NeBot] (u : Limits β l L (fun _ => c) (fun _ => c)) (h : Scaling β l L r p)

include u h

theorem flux (ht : t ∈ halfSegment I) (hT : Tendsto T l (𝓝[halfSegment I] t)) :
    Tendsto (fun i => ((L i).centre β).flux (T i)) l
      (𝓝 (waveFlux (forwardCoeff r p) (backwardCoeff r p) t)) := by
  obtain ⟨Y,hY⟩ := h.regime
  have ht' := (physical_flux h ht hT).add (u.fused_zero hY ht hT)
  rw [add_zero] at ht'
  exact ht'

theorem integrated :
    Tendsto (fun i => across I ((L i).centre β).flux) l
      (𝓝 (-(Real.pi:ℂ)*(r+p))) := by
  let a := forwardCoeff r p
  let b := backwardCoeff r p
  let F := fun i z => ((L i).centre β).flux z - waveFlux a b z
  have hu : TendstoUniformlyOn F (fun _ => 0) l (halfSegment I) := by
    apply compact_limit HarmonicBox.compact
    intro t ht
    have : (𝓝[halfSegment I] t).NeBot := nhdsWithin_neBot_of_mem ht
    have ht' := (u.comp tendsto_fst).flux (h.comp tendsto_fst) ht
      (tendsto_snd (f := l))
    have hv := (waveFlux_diff a b (segment_upper (half_sub _ ht))).continuousAt.tendsto.comp
      (tendsto_snd (f := l) (g := 𝓝[halfSegment I] t) |>.mono_right nhdsWithin_le_nhds)
    have he := ht'.sub hv
    rw [show waveFlux a b t = waveFlux (forwardCoeff r p) (backwardCoeff r p) t from rfl,
      sub_self] at he
    exact he
  have ht : TendstoUniformlyOn (fun i x => F i ((x:ℝ)+I)) 0 l
      (Set.uIcc (-(1/2)) 0) :=
    (hu.comp (fun x : ℝ => (x:ℂ)+I)).mono (fun _ hx => half_interval hx)
  have he := (TendstoUniformlyOn.tendsto_intervalIntegral_nhds_zero (μ := volume) ht).add
    (tendsto_const_nhds (x := across I (waveFlux a b)))
  rw [zero_add] at he
  rw [← show across I (waveFlux a b) = -(Real.pi:ℂ)*(r+p) by
    rw [waveFlux_integral]; unfold a forwardCoeff; ring]
  obtain ⟨Y,hY⟩ := h.regime
  refine he.congr' ?_
  filter_upwards [u.centre_along hY] with i hi
  change (∫ x : ℝ in -(1/2)..0, ((L i).centre β).flux (x+I) - waveFlux a b (x+I)) +
    across I (waveFlux a b) = _
  rw [intervalIntegral.integral_sub hi.flux_integrable
    ((waveFlux_continuous a b).intervalIntegrable _ _),across,sub_add_cancel]
  rfl

end Limits

end Quench.Potts.Three.Spectral
end

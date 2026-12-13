module

public import Quench.Three.Fusion.Centre

/-!
# The fused fields and their derivatives on the central segment

Local uniform convergence on an open strip implies the same
convergence for the derivatives on a compact subsegment. Thus the
skew product of the two fused logarithms has zero limit, even when
the evaluation point moves along the segment.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex Contour Inversion

variable {ι : Type*} {β : Bulk ell} {l : Filter ι} {N : ι → ℕ}
  {L : ∀ i, Level (N i)} {Y : ι → ℝ} {T : ι → ℂ} {t c : ℂ}

theorem half_inside (hT : Tendsto T l (𝓝[halfSegment I] t)) :
    Tendsto T l (𝓝[fullSegment I] t) :=
  hT.mono_right (nhdsWithin_mono _ (half_sub _))

theorem half_move (hT : Tendsto T l (𝓝[halfSegment I] t)) :
    Tendsto (fun i => T i + 1/2) l (𝓝[fullSegment I] (t+1/2)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(hT.mono_right nhdsWithin_le_nhds).add_const _,
    (hT.eventually self_mem_nhdsWithin).mono fun _ ht => half_shift ht⟩

theorem fixed_segment (ht : t ∈ fullSegment I) :
    Tendsto (fun _ : ι => t) l (𝓝[fullSegment I] t) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,.of_forall fun _ => ht⟩

namespace Limits

variable [l.NeBot] (u : Limits β l L (fun _ => c) (fun _ => c)) (h : Regime β l L Y)

include u h

theorem segment_z (ht : t ∈ fullSegment I) (hT : Tendsto T l (𝓝[fullSegment I] t)) :
    Tendsto (fun i => (L i).z (T i)) l (𝓝 c) := by
  have hx : |t.re| ≤ 1/2 := Frame.in_strip ht
  exact moving_constant (u.z_locally h) (by linarith) (hT.mono_right nhdsWithin_le_nhds)

theorem segment_w (ht : t ∈ fullSegment I) (hT : Tendsto T l (𝓝[fullSegment I] t)) :
    Tendsto (fun i => (L i).w (T i)) l (𝓝 c) := by
  have hx : |t.re| ≤ 1/2 := Frame.in_strip ht
  exact u.W_moving h (by linarith) (hT.mono_right nhdsWithin_le_nhds)

theorem segment_a (ht : t ∈ fullSegment I) (hT : Tendsto T l (𝓝[fullSegment I] t)) :
    Tendsto (fun i => ((L i).centre β).a (T i)) l (𝓝 (Frame.centreLog c)) :=
  (Frame.centre_continuous u.re_nonzero).tendsto.comp (u.segment_z h ht hT)

theorem segment_c (ht : t ∈ fullSegment I) (hT : Tendsto T l (𝓝[fullSegment I] t)) :
    Tendsto (fun i => ((L i).centre β).c (T i)) l (𝓝 (Frame.centreLog c)) :=
  (Frame.centre_continuous u.re_nonzero).tendsto.comp (u.segment_w h ht hT)

theorem segment_deriv (ht : t ∈ fullSegment I) (hT : Tendsto T l (𝓝[fullSegment I] t)) :
    Tendsto (fun i => deriv ((L i).centre β).a (T i)) l (𝓝 0) := by
  have hx : |t.re| ≤ 1/2 := Frame.in_strip ht
  have hd := (u.z_locally h).deriv (.of_forall z_diff_window) (window_open _)
  simp only [deriv_const'] at hd
  have hd' := moving_constant hd (t := t) (by linarith) (hT.mono_right nhdsWithin_le_nhds)
  have hc : c ≠ 0 := fun he => u.re_nonzero (by rw [he,zero_re])
  have hv := hd'.div (u.segment_z h ht hT) hc
  rw [zero_div] at hv
  refine hv.congr' ?_
  filter_upwards [u.centre_along h,hT.eventually self_mem_nhdsWithin] with i hi ht
  have he := (hi.reads _ ht).Z.branch.hasDeriv.deriv
  rw [he,deriv.fun_neg,neg_div_neg_eq]
  rfl

theorem fused_zero (ht : t ∈ halfSegment I) (hT : Tendsto T l (𝓝[halfSegment I] t)) :
    Tendsto (fun i => Frame.skew ((L i).centre β).a ((L i).centre β).c (T i)) l (𝓝 0) := by
  have h₁ := u.segment_c h (half_sub I ht) (half_inside hT)
  have h₂ := u.segment_c h (half_shift ht) (half_move hT)
  have h₃ := u.segment_deriv h (half_sub I ht) (half_inside hT)
  have h₄ := u.segment_deriv h (half_shift ht) (half_move hT)
  have hv := (h₁.mul h₄).sub (h₃.mul h₂)
  rw [mul_zero,zero_mul,sub_zero] at hv
  exact hv

end Limits

end Quench.Potts.Three.Spectral
end

module

public import Quench.Three.Fusion.FluxLimit

/-!
# The three-state contour sum rule

The finite scalar equals the residue class determined by the charge.
At fixed positive height all the fused quantities converge to values
fixed by the plateau root. The remaining integral is the contribution
of the propagating harmonic, so this calculation needs no second
limit in the height.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex Contour Inversion Quench.Potts.Three.Spectral.Frame

variable {ι : Type*} {β : Bulk ell} {l : Filter ι} {N : ι → ℕ}
  {L : ∀ i, Level (N i)} {c d : ℂ} {r p : ℝ}

theorem Scaling.pair_zero (h : Scaling β l L r p) :
    Tendsto (fun i => Frame.pair ((L i).centre β).b I) l (𝓝 0) := by
  have hm := half_sub I (half_start I_re)
  have hp := half_shift (half_mem I_re)
  have hb := (h.B_moving hm (fixed_segment hm)).clog one_mem_slitPlane
  have hb' := (h.B_moving hp (fixed_segment hp)).clog one_mem_slitPlane
  have ht := hb.add hb'
  rw [log_one,add_zero] at ht
  exact ht

namespace Limits

variable [l.NeBot] (u : Limits β l L (fun _ => c) (fun _ => c)) (h : Scaling β l L r p)

include u h

theorem first_vanish :
    Tendsto (fun i => Frame.X (L i) I) l (𝓝 0) := by
  obtain ⟨Y,hY⟩ := h.regime
  have ht := half_sub I (half_mem I_re)
  have hv := ((scale_vanish (t := I) (by simp) h.large).mul
    (u.segment_z hY ht (fixed_segment ht))).neg
  rw [zero_mul,neg_zero] at hv
  exact hv

theorem static_limit :
    Tendsto (fun i => core (-(L i).w I) (-(L i).z I) (((L i).centre β).a I)
      (((L i).centre β).c I)
      (Frame.pair ((L i).centre β).c I - Frame.pair ((L i).centre β).b I)) l
      (𝓝 (plateauNumber c)) := by
  obtain ⟨Y,hY⟩ := h.regime
  have ht := half_sub I (half_mem I_re)
  have hm := half_sub I (half_start I_re)
  have hp := half_shift (half_mem I_re)
  have hc := ((u.segment_c hY hm (fixed_segment hm)).add
    (u.segment_c hY hp (fixed_segment hp))).sub h.pair_zero
  rw [sub_zero] at hc
  exact core_limit (u.segment_w hY ht (fixed_segment ht)).neg
    (u.segment_z hY ht (fixed_segment ht)).neg (u.segment_a hY ht (fixed_segment ht))
    (u.segment_c hY ht (fixed_segment ht)) hc u.plateau_left u.plateau_left

theorem sum_rule (hq : β.Quadratic) (he : ∀ᶠ i in l, endNumber (L i) = d) :
    res d = res (plateauNumber c + -(Real.pi:ℂ)*(r+p)) := by
  obtain ⟨Y,hY⟩ := h.regime
  have ht := half_sub I (half_mem I_re)
  have hw := (u.segment_w hY ht (fixed_segment ht)).neg
  have hz := (u.segment_z hY ht (fixed_segment ht)).neg
  have hx := u.first_vanish h
  have h₀ : (0:ℂ).re < 1 := by norm_num
  have hv := ((li_limit hx h₀).add (u.static_limit h)).add (u.integrated h)
  rw [li_zero,zero_add] at hv
  refine res_limit tendsto_const_nhds hv ?_
  filter_upwards [h.positive,u.centre_along hY,eventual_left hx h₀,
    eventual_left hw u.plateau_left,eventual_left hz u.plateau_left,small_principal h.pair_zero,he]
    with i hn ha hx hw hz hb hd
  rw [← hd,← ha.far_value hn I_re (by simp) hq]
  refine ((L i).centre β).central (L i) hx hw hz ?_
  rw [(ha.lift1 hn I_re).1] at hb
  exact hb.symm

end Limits

end Quench.Potts.Three.Spectral
end

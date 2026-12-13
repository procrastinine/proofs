module

public import Quench.Three.Fusion.Leading
public import Quench.Three.Fusion.ScalarLimit

/-!
# A logarithm of the physical row on the full central segment

Because B tends to one through both edges, its principal logarithm
is small. The logarithm of B squared from the cubic estimate is
also small there. Their exponentials then determine the factor of
two without a winding ambiguity.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex Contour Inversion Cubic

variable {ι : Type*} {β : Bulk ell} {l : Filter ι} {N : ι → ℕ}
  {L : ∀ i, Level (N i)} {r p : ℝ} {t : ℂ} {T : ι → ℂ}

theorem segment_im (h : t ∈ fullSegment I) : t.im = 1 := by
  have ht := le_antisymm h.2.2.2 h.2.2.1
  simpa using ht

theorem recover_log {g a b : ℂ} (ha : ‖a‖ ≤ 1) (hg : ‖g-a‖ ≤ 1)
    (he : exp g = b^2) (hb : b ≠ 0) (h : log (exp (2*log b)) = 2*log b) :
    g = 2*log b := by
  have hn : |g.im| < Real.pi :=
    (abs_im_le_norm g).trans_lt ((norm_le_norm_sub_add g a).trans_lt
      ((add_le_add hg ha).trans_lt (by linarith [Real.pi_gt_three])))
  rw [← h,two_mul,exp_add,exp_log hb,← sq,← he,log_exp (abs_lt.mp hn).1 (abs_lt.mp hn).2.le]

namespace Scaling

variable (h : Scaling β l L r p)

include h

theorem B_moving (ht : t ∈ fullSegment I) (hT : Tendsto T l (𝓝[fullSegment I] t)) :
    Tendsto (fun i => (L i).B β (T i)) l (𝓝 1) := by
  obtain ⟨Y,hY⟩ := h.regime
  exact hY.B_closed.tendsto_comp continuousWithinAt_const (Frame.in_strip ht)
    (hT.mono_right (nhdsWithin_mono _ fun _ hw => Frame.in_strip hw))

theorem B_error (ht : t ∈ fullSegment I) (hT : Tendsto T l (𝓝[fullSegment I] t)) :
    ∀ᶠ i in l, ‖(N i : ℂ)*(2*log ((L i).B β (T i))) -
      harmonic (N i*(L i).rate β) (N i*(L i).momentum) (T i)‖ ≤
      bound 1 * (|r|+3)^3 / (N i:ℝ)^2 := by
  have h₀ := h.B_moving ht hT
  have hB := (h₀.clog one_mem_slitPlane).const_mul 2
  rw [log_one,mul_zero] at hB
  have ha := harmonic_limit h.rate_zero h.momentum_zero (hT.mono_right nhdsWithin_le_nhds)
  rw [show harmonic 0 0 t = 0 by simp [harmonic]] at ha
  have hm := (tendsto_const_nhds (x := |r|+3)).div_atTop h.real_large
  have hb := (hm.pow 3).const_mul (bound 1)
  rw [zero_pow (by decide),mul_zero] at hb
  filter_upwards [h.positive,h.small,hT.eventually self_mem_nhdsWithin,
    h₀.eventually_ne one_ne_zero,Frame.small_principal hB,hm.eventually (gt_mem_nhds (radius_pos 1)),
    hb.eventually (gt_mem_nhds zero_lt_one),ha.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))]
    with i hn hs hs' hne hlog hr h₁ h₂
  have hi : |(T i).im| ≤ 1 := by rw [segment_im hs',abs_one]
  obtain ⟨g,he,hg⟩ := (L i).harmonic_estimate h.wide hn (by positivity) (le_of_lt hr)
    hs (Frame.in_strip hs') hi
  have hg' := recover_log (le_of_lt h₂) (hg.trans (le_of_lt h₁)) he hne hlog
  rw [← hg',← harmonic_scale,← mul_sub,norm_mul,norm_natCast]
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq ?_
  field_simp

theorem B_log (ht : t ∈ fullSegment I) (hT : Tendsto T l (𝓝[fullSegment I] t)) :
    Tendsto (fun i => (N i:ℂ)*log ((L i).B β (T i))) l (𝓝 (harmonic r p t / 2)) := by
  have hu := harmonic_limit h.rate h.momentum (hT.mono_right nhdsWithin_le_nhds)
  have hv := (tendsto_const_nhds (x := bound 1 * (|r|+3)^3)).div_atTop
    ((tendsto_pow_atTop (n := 2) (by decide)).comp h.real_large)
  have hd := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (h.B_error ht hT) hv)
  have he := (hd.add hu).div_const 2
  rw [zero_add] at he
  exact he.congr fun i => by rw [sub_add_cancel]; ring

end Scaling

end Quench.Potts.Three.Spectral
end

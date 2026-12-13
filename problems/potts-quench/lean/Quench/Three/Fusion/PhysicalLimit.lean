module

public import Quench.Three.Fusion.Regime
public import Quench.Protocol.Normal
public import Quench.Potts.Analytic.ScaleInterior

/-!
# Convergence of the physical row in the open strip

A vanishing endpoint deficit forces the physical shift to approach
the identity and its principal phase to approach zero. Julia's
inequality then fixes the sign of B throughout the physical strip.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Real Inversion

variable {ι : Type*} {β : Bulk ell} {l : Filter ι} {N : ι → ℕ}
  {L : ∀ i, Level (N i)} {t : ℂ}

theorem scale_vanish (h : |t.re| < 1/2) (hn : Tendsto N l atTop) :
    Tendsto (fun i => parityFactor (N i) * scale t ^ (2*N i)) l (𝓝 0) := by
  suffices hv : Tendsto (fun i => scale t ^ (2*N i)) l (𝓝 0) by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hv ⊢
    simpa only [norm_mul,parityFactor_norm,one_mul] using hv
  have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (scale_inside h)).comp hn
  simpa only [Function.comp_apply, mul_comm 2, pow_mul, zero_pow (by decide : (2:ℕ)≠0)] using
    ht.pow 2

theorem correction_vanish (C : Type*) [Fintype C] (hn : Tendsto N l atTop) (z : ℂ) :
    Tendsto (fun i => correction C (N i) z) l (𝓝 0) := by
  have hn' : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hd : Tendsto (fun i => ‖(↑(2*(N i:ℝ)):ℂ)+stripSin z‖) l atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [hn'.eventually (eventually_ge_atTop (b+‖stripSin z‖))] with i hi
    have h := norm_sub_norm_le (↑(2*(N i:ℝ)):ℂ) (-stripSin z)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_neg,
      sub_neg_eq_add] at h
    linarith [Nat.cast_nonneg (α := ℝ) (N i)]
  have ht : Tendsto (fun i => stripSin z / (↑(2*(N i:ℝ))+stripSin z)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_div]
    exact tendsto_const_nhds.div_atTop hd
  simpa only [correction,mul_zero] using ht.const_mul (↑((q C-1)/2:ℝ) : ℂ)

theorem momentum_zero (hn : Tendsto N l atTop)
    (hδ : Tendsto (fun i => (L i).deficit β) l (𝓝 0)) :
    Tendsto (fun i => (L i).momentum) l (𝓝 0) := by
  have ht : Tendsto (fun i => (L i).value ((shift (finRotate (N i)).symm).map Complex.ofReal))
      l (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hh := (hδ.const_mul 2).div_const π
    rw [mul_zero,zero_div] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    rw [norm_sub_rev, le_div_iff₀' pi_pos]
    exact (L i).endpoint_distance β hi ell_three ell_pos.le ell_upper
  have hm := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp ht
  rw [Complex.arg_one] at hm
  exact hm

theorem reduced_one (hn : Tendsto N l atTop)
    (hδ : Tendsto (fun i => (L i).deficit β) l (𝓝 0))
    (h : t ∈ Pick.strip) : Tendsto (fun i => (L i).reduced β t) l (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh := (((hδ.const_mul 4).div_const π).mul_const (exp (π*|t.im|))).div_const (sin (π*t.re))
  rw [mul_zero,zero_div,zero_mul,zero_div] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  rw [norm_sub_rev]
  exact (L i).reduced_julia β hi ell_three ell_pos.le ell_upper h

theorem B_one (hn : Tendsto N l atTop)
    (hδ : Tendsto (fun i => (L i).deficit β) l (𝓝 0))
    (h : |t.re| < 1/2) : Tendsto (fun i => (L i).B β t) l (𝓝 1) := by
  have hs := abs_lt.mp h
  have ht : t+1/2 ∈ Pick.strip := by simp [Pick.strip]; constructor <;> linarith
  have hm := (((momentum_zero hn hδ).ofReal.mul_const Complex.I).neg.div_const 2).cexp
  have hb := (hm.mul (reduced_one hn hδ ht)).mul (correction_vanish Colour hn (t+1/2)).cexp
  simpa only [Level.B_reduced, Level.phase, Complex.ofReal_zero, zero_mul, neg_zero, zero_div,
    Complex.exp_zero, one_mul] using hb

theorem B_locally [l.NeBot] (hn : Tendsto N l atTop)
    (hδ : Tendsto (fun i => (L i).deficit β) l (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun i => (L i).B β) (fun _ => 1) l (window (1/2)) := by
  have hU := window_open (1/2)
  have hb : Protocol.LocalBound l (fun i => (L i).B β) (window (1/2)) := by
    refine Protocol.LocalBound.of_bounded hU (by positivity : 0 < √3) ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi z hz
    exact (L i).B_bound β hi (show |z.re| ≤ 1/2 from le_of_lt hz)
  exact hb.uniformOn hU (.of_forall fun i z h =>
    ((L i).B_diff β (show |z.re| ≤ 1/2 from le_of_lt h)).differentiableWithinAt) (fun _ => B_one hn hδ)

end Quench.Potts.Three.Spectral
end

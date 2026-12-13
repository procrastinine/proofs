module

public import Quench.Three.Dilation.Series

/-!
# Identifying the amplitudes by tilted temperatures

After continuing an equality from conjugate temperatures, a single
generic tilt separates every label. Its thermal transform determines
all the coefficients. This also recovers their continuity in the
circumference from inversion on the physical slice.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Complex Filter Topology FourPhase Quench.Potts.Three.Modular
open scoped Real ComplexConjugate

variable {A B : Label → ℂ} {M N : ℝ → ℝ}

theorem coefficients (ha : Small A M) (hb : Small B N)
    (h : ∀ z : ℂ, 0 < z.re → traceOf A z (conj z) = traceOf B z (conj z)) :
    A = B := by
  obtain ⟨w,_,hw,hi⟩ := separating one_pos
  let Z (y : ℝ) := ((y * Real.exp (π*w) : ℝ) : ℂ)
  let W (y : ℝ) := ((y * Real.exp (-(π*w)) : ℝ) : ℂ)
  have hz (y : ℝ) (hy : 0 < y) : 0 < (Z y).re := mul_pos hy (Real.exp_pos _)
  have ht (y : ℝ) (hy : 0 < y) : 0 < (W y).re := mul_pos hy (Real.exp_pos _)
  have he (y : ℝ) (a : Label) :
      Real.exp (-y*a.tilt w) • (A-B) a =
        A a * modeAt a (Z y) (W y) - B a * modeAt a (Z y) (W y) := by
    rw [real_smul,Pi.sub_apply,← sub_mul,mul_comm,modeAt_tilt]
  have hs : Summable (fun a => ‖Real.exp (-a.tilt w) • (A-B) a‖) := by
    refine ((ha.summable (hz 1 one_pos) (ht 1 one_pos)).sub
      (hb.summable (hz 1 one_pos) (ht 1 one_pos))).norm.congr fun a => ?_
    simpa only [neg_one_mul] using congrArg norm (he 1 a).symm
  have he' : ∀ᶠ y : ℝ in atTop, (∑' a, Real.exp (-y*a.tilt w) • (A-B) a) = 0 := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp_rw [he]
    rw [(ha.summable (hz y hy) (ht y hy)).tsum_sub (hb.summable (hz y hy) (ht y hy)),
      sub_eq_zero]
    exact conjugate_identity ha.analytic hb.analytic h (hz y hy) (ht y hy)
  exact sub_eq_zero.mp (funext (thermal_injective hi (finite_tilt hw) hs he'))

theorem small_compact {ι : Type*} {v : Ultrafilter ι} {F : ι → Label → ℂ}
    (h : ∀ᶠ i in v, Small (F i) M) :
    ∃ G : Label → ℂ, Small G M ∧ ∀ a, Tendsto (fun i => F i a) v (𝓝 (G a)) := by
  have ht (a : Label) : ∃ z : ℂ, Tendsto (fun i => F i a) v (𝓝 z) := by
    have hu : (↑(v.map (fun i => F i a)) : Filter ℂ) ≤
        𝓟 (Metric.closedBall 0 (M 1 * Real.exp (1*a.rate))) := by
      rw [Ultrafilter.coe_map,le_principal_iff]
      exact h.mono fun i hi => Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        exact hi _ one_pos a)
    obtain ⟨z,_,hz⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ hu
    rw [Ultrafilter.coe_map] at hz
    exact ⟨z,hz⟩
  choose G hG using ht
  refine ⟨G,?_,hG⟩
  exact fun x hx a => le_of_tendsto (hG a).norm (h.mono fun _ hi => hi x hx a)

structure Annuli where
  A : ℝ → Label → ℂ
  C : ℝ → ℝ
  small (r : ℝ) : Small (A r) (fun x => weight r * C x)
  exchange (r : ℝ) (z : ℂ) : 0 < z.re →
    traceOf (A (r+Real.log ‖z‖)) z⁻¹ (conj z)⁻¹ = traceOf (A r) z (conj z)

namespace Annuli

variable (H : Annuli)

theorem nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ H.C x :=
  nonneg_of_mul_nonneg_right ((H.small 0).nonneg hx) (weight_pos 0)

theorem weight_local (r : ℝ) :
    ∀ᶠ t in 𝓝 r, Small (H.A t) (fun x => (weight r+1) * H.C x) := by
  have hc : Continuous weight := by unfold weight; fun_prop
  filter_upwards [(hc.tendsto r).eventually (gt_mem_nhds (lt_add_one (weight r)))] with t ht
  intro x hx a
  exact (H.small t x hx a).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.le (H.nonneg hx))
      (Real.exp_pos _).le)

theorem continuous (a : Label) : Continuous (fun r => H.A r a) := by
  rw [continuous_iff_continuousAt]
  intro r
  rw [ContinuousAt,tendsto_iff_ultrafilter]
  intro v hv
  have hB := (H.weight_local r).filter_mono hv
  obtain ⟨B,hb,hb'⟩ := small_compact hB
  suffices B = H.A r by simpa only [this] using hb' a
  refine coefficients hb (H.small r) ?_
  intro z hz
  let Z (t : ℝ) := (Real.exp (r-t):ℂ)*z
  have ht : Tendsto Z v (𝓝 z) := by
    have hh : Continuous Z := by unfold Z; fun_prop
    simpa only [Z,sub_self,Real.exp_zero,ofReal_one,one_mul] using (hh.tendsto r).mono_left hv
  have he := trace_tendsto hB hb' ht (continuous_conj.continuousAt.tendsto.comp ht)
    hz (by simpa using hz)
  let c := r+Real.log ‖z‖
  have h := trace_tendsto (B := fun _ : ℝ => H.A c) (A := H.A c)
    (z := z⁻¹) (w := (conj z)⁻¹) (.of_forall (fun _ => H.small c) :
      ∀ᶠ _t in v, Small (H.A c) (fun x => weight c * H.C x)) (fun _ => tendsto_const_nhds)
    (ht.inv₀ (positive_ne hz)) ((continuous_conj.continuousAt.tendsto.comp ht).inv₀
      (by simpa using positive_ne hz)) (inverse_pos hz) (inverse_pos (by simpa using hz : 0 < (conj z).re))
  rw [← H.exchange r z hz]
  refine tendsto_nhds_unique he (h.congr ?_)
  intro t
  have hp : 0 < (Z t).re := by unfold Z;rw [re_ofReal_mul];exact mul_pos (Real.exp_pos _) hz
  have hc : c = t + Real.log ‖Z t‖ := by
    unfold Z
    rw [norm_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr (positive_ne hz)),Real.log_exp]
    unfold c
    ring
  rw [hc]
  exact H.exchange t _ hp

end Annuli

end Quench.Potts.Three.Magnetic.Dilation

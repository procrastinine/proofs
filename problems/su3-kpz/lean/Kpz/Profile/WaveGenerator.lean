module

public import Kpz.Profile.WaveRoots

/-!
# The frequency of a cyclic one-parameter group

A group of unitary multipliers which is strongly differentiable on
the cyclic vector has a real measurable frequency. No joint
continuity of the characters in the time parameter is required.
-/
@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory WeakDual
open scoped ComplexConjugate InnerProductSpace CompactlySupported ENNReal

namespace Kpz.Profile.Cut

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]


variable {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}


variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {π : X → Y}

namespace CyclicSpectrum

theorem frequency (D : CyclicSpectrum ρ e ν π) (f : ℝ → C(X,ℂ))
    (h₀ : f 0 = 1) (hadd : ∀ s t, f (s+t) = f s * f t)
    (hu : ∀ t x, ‖f t x‖ = 1) {w : H} (hd : HasDerivAt (fun t => ρ (f t) e) w 0) :
    ∃ ω : Y → ℝ, Measurable ω ∧ ∀ t : ℝ, ∀ᵐ x ∂cyclicLaw ρ e,
      Complex.exp ((t:ℂ) * ω (π x) * Complex.I) = f t x := by
  have hp (t : ℝ) (n : ℕ) : f (n*t) = f t ^ n := by
    induction n with
    | zero => simp [h₀]
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,hadd,ih,pow_succ]
  let g (t : ℝ) (n : ℕ) := (n : ℂ) • (f (t/n) - f 0)
  have hg (t : ℝ) : Tendsto (fun n => ρ (g t n) e) atTop (𝓝 ((t:ℂ) • w)) := by
    simp only [g,map_smul,map_sub,smul_apply,sub_apply]
    exact vector_slope hd t
  have hw : w ∈ cyclicSpace ρ e := by
    have h := hg 1
    rw [Complex.ofReal_one,one_smul] at h
    exact (cyclicSpace_closed ρ e).mem_of_tendsto h
      (.of_forall fun n => (orbit ρ e (g 1 n)).property)
  let W := D.transform ⟨w,hw⟩
  have he (t : ℝ) : ∀ᵐ x ∂cyclicLaw ρ e,
      Complex.exp ((t:ℂ) * W (π x)) = f t x := by
    have hl : Tendsto (fun n => orbit ρ e (g t n)) atTop
        (𝓝 ((t:ℂ) • (⟨w,hw⟩ : cyclicSpace ρ e))) := tendsto_subtype_rng.mpr (hg t)
    have hl' := D.transform.continuous.continuousAt.tendsto.comp hl
    rw [D.transform.map_smul] at hl'
    obtain ⟨m,hm,hc⟩ := (tendstoInMeasure_of_tendsto_Lp hl').exists_seq_tendsto_ae
    filter_upwards [D.law.quasiMeasurePreserving.ae hc,
      D.law.quasiMeasurePreserving.ae (Lp.coeFn_smul (t:ℂ) W),
      ae_all_iff.mpr (fun n => D.formula (g t n))] with x hx hx' hf
    have hs : Tendsto (fun i => (m i:ℂ) * (f (t / m i) x - 1)) atTop
        (𝓝 ((t:ℂ) * W (π x))) := by
      change Tendsto (fun i => D.transform (orbit ρ e (g t (m i))) (π x)) atTop
        (𝓝 (((t:ℂ) • W) (π x))) at hx
      rw [hx'] at hx
      refine hx.congr (fun i => ?_)
      rw [hf]
      simp only [g,h₀,ContinuousMap.smul_apply,ContinuousMap.sub_apply,
        ContinuousMap.one_apply,smul_eq_mul]
    have hr := root_limit (z := fun i => f (t/m i) x) hm.tendsto_atTop hs
    apply tendsto_nhds_unique hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hm.tendsto_atTop.eventually (eventually_ne_atTop 0)] with i hi
    rw [← ContinuousMap.pow_apply,← hp,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hi)]
  refine ⟨fun y => (W y).im,Complex.measurable_im.comp (Lp.stronglyMeasurable W).measurable,
    fun t => ?_⟩
  filter_upwards [he t,he 1] with x hx h1
  rw [Complex.ofReal_one,one_mul] at h1
  have hz := congrArg norm h1
  rw [Complex.norm_exp,hu,Real.exp_eq_one_iff] at hz
  have hI := Complex.re_add_im (W (π x))
  rw [hz,Complex.ofReal_zero,zero_add] at hI
  rw [mul_assoc,hI,hx]

end CyclicSpectrum

end Kpz.Profile.Cut

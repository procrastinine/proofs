import Kpz.ModeExclusion.Signal

/-!
# The lag test from static and dynamic scalar covariances

If an observable has a nonzero projection onto scalar fields transported
at an absolutely continuous range of speeds, its covariances have a
positive harmonic signal. For the centered square of a spin block
the same result holds for its fourth cumulant.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ}

variable [SFinite μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J : ℕ → MarkSpace μ →ₗᵢ[ℝ] H} {U : ℝ → H →ₗᵢ[ℝ] H} {M : ℝ}
    {S : Submodule ℝ (Lp ℝ 2 μ)} {Q : ℝ → ℝ → H} {C : S → ℝ}

variable [CompleteSpace H] {A : ℝ → H} {r : ℝ}

theorem StaticCovariance.lower (hs : StaticCovariance (packet A) J S C)
    (ha : WhiteBlock A r M) (hr : 0 < r) (hc : Homogeneous U A A)
    (hw : Measurable w) (hd : μ.map w ≪ volume) (hf : FreeTransport U J w S) :
    ∃ R : Set ℝ, volume R ≠ 0 ∧ ∀ v ∈ R, ∃ b B : ℝ, 0 < b ∧ ∀ m, ∀ᶠ t : ℕ in atTop,
      b*scale m - B ≤ total m (flat.lag (correlation U A A) v t) := by
  obtain ⟨ψ,hψ,hp⟩ := hs.projection
    (fun t ht x => Real.le_sqrt_of_sq_le (packet_bound ha hr t ht x)) hw hf
  obtain ⟨R,hR,hl⟩ := overlap_signal hw hd hψ
  refine ⟨R,hR,fun v hv => ?_⟩
  obtain ⟨b,hb,hl'⟩ := hl v hv
  refine ⟨b,(M*flat.K*r+1)/2,hb,fun m => (hp v).lag_lower
    (f:=fun t => flat.lag (correlation U A A) v t) ?_
    (fun t ht => packet_lag ha hc v t (by exact_mod_cast ht))
    (advected_inner hw ψ v) hl' m⟩
  intro t ht i
  rw [evolving,LinearIsometry.norm_map]
  exact packet_bound ha hr t (by exact_mod_cast ht) _

lemma total_error {F G : Kernel} {v : ℝ}
    (he : ∀ j : ℕ, Tendsto (fun t => flat.lag F v t j - 6*flat.lag G v t j) atTop (𝓝 0))
    (m : ℕ) :
    Tendsto (fun t => total m (flat.lag F v t) - 6*total m (flat.lag G v t)) atTop (𝓝 0) := by
  have h := total_tendsto (g:=fun j t => flat.lag F v t j - 6*flat.lag G v t j)
    (a:=fun _ => 0) he m
  have e : total m (fun _ => 0) = 0 := by simp [total]
  rw [e] at h
  refine h.congr fun t => ?_
  unfold total
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable {W : Triple H r M} {F : Kernel} {f D : ℝ → ℝ}

/-- One nonzero static scalar test, together with free scalar
transport and sublinear spin broadening, forces a harmonic signal
on a positive-measure set of velocities. -/
theorem BlockField.harmonic (h : BlockField U W F) (hr : 0 < r)
    (hs : SpinScale (correlation U W.Z W.Z) f D)
    (hc : StaticCovariance (packet W.Q) J S C)
    (hw : Measurable w) (hd : μ.map w ≪ volume) (hf : FreeTransport U J w S) :
    ∃ R : Set ℝ, volume R ≠ 0 ∧ HarmonicSignal flat F R := by
  obtain ⟨R,hR,hl⟩ := hc.lower W.second hr h.second hw hd hf
  refine ⟨R,hR,fun v hv => ?_⟩
  obtain ⟨b,B,hb,he⟩ := hl v hv
  refine ⟨6*b,6*B+1,by positivity,fun m => ?_⟩
  have ht := total_error (h.lag_error hr hs v) m
  intro hn
  have hu : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨n,h₁,h₂,h₃⟩ := ((he m).and ((hu.eventually (ht.eventually
    (lt_mem_nhds (by norm_num : (-1:ℝ)<0)))).and (hu.eventually hn))).exists
  exact h₃ (by linarith)

end Kpz.ModeExclusion

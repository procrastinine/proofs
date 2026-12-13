module

public import Quench.Response.HighFrequency

/-!
# Two sufficient criteria for lattice quench universality

We assume equilibrium spectral positivity, momentum in the first Brillouin
zone, an exponential bound outside some propagation cone, and a Hölder
bound at the origin at microscopic times. These hypotheses are uniform
in the sequence of spectra. The normalization can be obtained either from
an equal-time row or from imaginary-time measurements at one site.

The conclusions include the joint spectral limit and local uniform
convergence of the signed-time response summed over all lattice sites.
No frequency-band estimates or compactness hypotheses are needed as inputs.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace Quench

def spatialScale (v : ℝ) (R : ℕ → ℝ) (i : ℕ) := v * R i

/-- Conditions independent of which equilibrium normalization is used.
The velocity in the exponential exterior estimate is an arbitrary finite
number. It need not coincide with either speed tested by the front. -/
structure LatticeExperiment (ν : ℕ → Measure Lab) (R : ℕ → ℝ) (v b : ℝ) : Prop where
  scale : ∀ i, 1 ≤ R i
  diverges : Tendsto R atTop atTop
  speed : 0 < v
  zone : ∀ i, ∀ᵐ q ∂ν i, |q.1| ≤ Real.pi * (v*R i)
  passive : ∀ i, Passive (ν i)
  propagation : ∃ B c V, ∀ i, Propagation (ν i) (v*R i) B b c V
  origin : ∃ D a, 0 ≤ D ∧ 0 < a ∧ ∀ i, OriginBound (ν i) (v*R i) (R i) D b a

variable {ν : ℕ → Measure Lab} {R : ℕ → ℝ} {v b D γ x A : ℝ}

theorem LatticeExperiment.pos (h : LatticeExperiment ν R v b) (i : ℕ) : 0 < R i :=
  zero_lt_one.trans_le (h.scale i)

theorem LatticeExperiment.sampling (h : LatticeExperiment ν R v b) (hb : b < 2)
    (hD : 0 ≤ D) (hm : ∀ i, ν i univ ≤ ENNReal.ofReal (D * R i ^ b)) :
    SamplingScale ν (spatialScale v R) atTop :=
  SamplingScale.of_growth h.pos h.diverges h.speed h.zone hD hb hm

theorem LatticeExperiment.spatial_diverges (h : LatticeExperiment ν R v b) :
    Tendsto (spatialScale v R) atTop atTop := h.diverges.const_mul_atTop h.speed

variable [∀ i, IsFiniteMeasure (ν i)]

theorem LatticeExperiment.bands (h : LatticeExperiment ν R v b) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hd : ∀ i, BandBlockBound (ν i) (v*R i) (R i) D b) :
    ∃ C, BandBounds ν R C b := by
  obtain ⟨B,c,V,hp⟩ := h.propagation
  obtain ⟨F,a,hF,ha,ho⟩ := h.origin
  have hB := (hp 0).amplitude
  have hc := (hp 0).rate
  let C := 128 * blockConstant v b D B (c/2) (blockSpacing V)
  let E := highConstant v b F B c V * (1-highRatio a)⁻¹
  have hC : 0 ≤ C := mul_nonneg (by norm_num)
    (blockConstant_nonneg h.speed b hD hB (half_pos hc) _)
  refine ⟨max C E,h.scale,h.diverges,hC.trans (le_max_left _ _),?_,?_⟩
  · intro i k M hM hm
    have hr : R i ≤ v*R i/v := by have := h.speed; field_simp; exact le_rfl
    exact ((hp i).main_band (h.passive i) h.speed hr hb hD (hd i) hM hm k).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_max_left C E) (Real.rpow_nonneg (zero_le_one.trans hM) _)))
  · intro i k
    exact ((hp i).terminal (h.passive i) h.speed (h.scale i) hb (ho i) hF ha k).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_max_right C E) (Real.rpow_nonneg (h.pos i).le _)))

theorem LatticeExperiment.row_sampling (h : LatticeExperiment ν R v b) (hb : b < 2)
    (hr : ∀ i, RowBound (ν i) (v*R i) D b) : SamplingScale ν (spatialScale v R) atTop := by
  have hv := h.speed
  have hD := (hr 0).constant
  apply h.sampling (D := D*v^b) hb (by positivity)
  intro i
  exact (hr i).total.trans_eq (by rw [Real.mul_rpow hv.le (h.pos i).le,mul_assoc])

theorem LatticeExperiment.spatial_bands (h : LatticeExperiment ν R v b) (hb : b < 1)
    (hr : ∀ i, RowBound (ν i) (v*R i) D b) : ∃ C, BandBounds ν R C b := by
  have hD := (hr 0).constant
  exact h.bands (hr 0).exponent (div_nonneg (by positivity) (sub_pos.mpr hb).le)
    (fun i => (hr i).bandBlockBound hb (h.passive i) _)

theorem LatticeExperiment.temporal_bands (h : LatticeExperiment ν R v b) (hb : b < 2)
    (hh : HeatBounds ν R D b) : ∃ C, BandBounds ν R C b := by
  have hd := mul_nonneg (Real.exp_pos 1).le hh.constant
  exact h.bands hh.exponent (clockConstant_nonneg hd hb)
    (fun i => hh.growth.bandBlockBound hd hb (h.passive i) _ _)

/-- The equilibrium observation is the spatial row at the scaled lattice
sites. The threshold is needed only on bounded momentum intervals. -/
theorem LatticeExperiment.spatial (h : LatticeExperiment ν R v b)
    (hb : b < 1) (hr : ∀ i, RowBound (ν i) (v*R i) D b)
    (ht : Threshold ν atTop γ) (hγ : |γ| ≤ 1)
    (hf : FrontSamples ν (spatialScale v R) atTop γ)
    (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A)
    (hm : SpatialSamples ν (spatialScale v R) atTop (fun r => ↑(A * r^(-2*x)))) :
    WeightedLimit ν atTop spaceWeight (continuum γ x A) ∧
      QuenchLimit ν (spatialScale v R) atTop x γ A := by
  have hD := (hr 0).constant
  obtain ⟨C,hc⟩ := h.spatial_bands hb hr
  have hn := h.row_sampling (by linarith) hr
  have hs := spatial_spectral_limit (row_growth (N := spatialScale v R) hr hb)
    (div_nonneg (by positivity) (sub_pos.mpr hb).le) hc hb ht hγ
    (hf.limitingFront hn hγ) hx (by linarith) hA (hm.spatialTests hn)
  obtain ⟨B,c,V,hp⟩ := h.propagation
  exact ⟨hs,hs.quenchLimit spaceWeight_labWeight.toPositiveWeight windowWeight_le_space hn
    h.spatial_diverges hp hx hx' hA⟩

/-- The equilibrium observation is a discrete positive progression of
imaginary times. Here the threshold must include all soft modes. -/
theorem LatticeExperiment.temporal (h : LatticeExperiment ν R v b)
    (hb : b < 2) (hh : HeatBounds ν R D b)
    (ht : SoftThreshold ν γ) (hγ : |γ| < 1)
    (hf : FrontSamples ν (spatialScale v R) atTop γ)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A)
    (hm : TimeSamples ν atTop a d (fun t => A * ((1-γ^2) ^ (-x) * t ^ (-2*x)))) :
    WeightedLimit ν atTop endpointWeight (continuum γ x A) ∧
      QuenchLimit ν (spatialScale v R) atTop x γ A := by
  obtain ⟨C,hc⟩ := h.temporal_bands hb hh
  have hn := h.sampling hb hh.constant hh.total
  have hs := temporal_endpoint_limit hh hc hb ht hγ (hf.limitingFront hn hγ.le)
    ha hd hx (by linarith) hA hm
  obtain ⟨B,c,V,hp⟩ := h.propagation
  exact ⟨hs,hs.quenchLimit endpointWeight_labWeight.toPositiveWeight windowWeight_le_endpoint
    hn h.spatial_diverges hp hx hx' hA⟩

end Quench
end

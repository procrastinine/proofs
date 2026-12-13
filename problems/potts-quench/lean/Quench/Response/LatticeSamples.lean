module

public import Quench.Response.Sampling

/-!
# Lattice observations of a scaled spectrum

The scaled lattice spacing is 1/n. Only two facts about the sequence of
spectra are used to transfer the observations to continuous coordinates.
Their momentum belongs to the scaled Brillouin zone and their mass grows
more slowly than n². Both apply at real, possibly nonintegral, n.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped ContDiff

namespace Quench

variable {n C : ℝ} {K : Set ℝ} {ν : Measure Lab}

theorem finite_grid (hn : 0 < n) (hk : IsCompact K) :
    ∃ S : Finset ℤ, ∀ j : ℤ, j ∉ S → (j:ℝ)/n ∉ K := by
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨N,hN⟩ := exists_nat_gt (M*n)
  refine ⟨Finset.Icc (-(N:ℤ)) (N:ℤ), fun j hj hx => hj ?_⟩
  have he : |(j:ℝ)/n| ≤ M := hM _ hx
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn] at he
  have ha := abs_le.mp (he.trans hN.le)
  rw [Finset.mem_Icc]
  exact_mod_cast ha

theorem latticeSum_finite (hn : 0 < n) (hk : IsCompact K) :
    ∃ S : Finset ℤ, ∀ f : ℝ → ℂ, (∀ X ∉ K, f X = 0) →
      latticeSum n f = (n : ℂ)⁻¹ * ∑ j ∈ S, f (j/n) := by
  obtain ⟨S,hS⟩ := finite_grid hn hk
  exact ⟨S,fun f hf => congrArg ((n:ℂ)⁻¹ * ·)
    (tsum_eq_sum (fun j hj => hf _ (hS j hj)))⟩

theorem latticeSum_integral (hn : 0 < n) (hk : IsCompact K) {F : Lab → ℝ → ℂ}
    (hs : ∀ q X, X ∉ K → F q X = 0) (hi : ∀ X, Integrable (fun q => F q X) ν) :
    Integrable (fun q => latticeSum n (F q)) ν ∧
      (∫ q, latticeSum n (F q) ∂ν) = latticeSum n (fun X => ∫ q, F q X ∂ν) := by
  obtain ⟨S,hS⟩ := latticeSum_finite hn hk
  have he (q : Lab) := hS (F q) (hs q)
  have he' : ∀ X ∉ K, (∫ q, F q X ∂ν) = 0 := by
    intro X hx
    simp only [hs _ _ hx,integral_zero]
  simp only [he,hS _ he']
  exact ⟨(integrable_finsetSum S (fun j _ => hi (j/n))).const_mul _,
    by rw [integral_const_mul, integral_finsetSum S (fun j _ => hi (j/n))]⟩

/-- The test can depend on the energy, provided the Fourier estimate holds
uniformly with respect to that parameter. -/
theorem lattice_probe [IsFiniteMeasure ν] (hn : 0 < n) (hz : ∀ᵐ q ∂ν, |q.1| ≤ Real.pi*n)
    {f : Lab → ℝ → ℂ} (hc : ∀ q, Continuous (f q)) (hk : IsCompact K)
    (hs : ∀ q X, X ∉ K → f q X = 0) (hC : 0 ≤ C)
    (hb : ∀ q u, ‖packetC (f q) u‖ ≤ C * softWeight u)
    (hi : ∀ X, Integrable (fun q => wave q.1 X * f q X) ν)
    (hj : Integrable (fun q => packetC (f q) q.1) ν) :
    ‖latticeSum n (fun X => ∫ q, wave q.1 X * f q X ∂ν) -
      ∫ q, packetC (f q) q.1 ∂ν‖ ≤ C * aliasMass * ((n^2)⁻¹ * ν.real univ) := by
  have h0 (q : Lab) (X : ℝ) (hX : X ∉ K) : wave q.1 X * f q X = 0 := by simp [hs q X hX]
  obtain ⟨h₁,h₂⟩ := latticeSum_integral hn hk h0 hi
  rw [← h₂, ← integral_sub h₁ hj]
  refine (norm_integral_le_of_norm_le_const (C := C * (n^2)⁻¹ * aliasMass) ?_).trans_eq (by ring)
  exact hz.mono fun q hq => sample_bound hn hq (hc q) (HasCompactSupport.intro hk (hs q)) hC (hb q)

variable {ι : Type*} {l : Filter ι} {νs : ι → Measure Lab} {N : ι → ℝ}

structure SamplingScale (νs : ι → Measure Lab) (N : ι → ℝ) (l : Filter ι) : Prop where
  pos : ∀ i, 0 < N i
  zone : ∀ i, ∀ᵐ q ∂νs i, |q.1| ≤ Real.pi*N i
  growth : Tendsto (fun i => ((N i)^2)⁻¹ * (νs i).real univ) l (𝓝 0)

theorem SamplingScale.transfer (h : SamplingScale νs N l)
    {F G : ι → ℂ} (he : ∀ i, ‖F i - G i‖ ≤ C * ((N i)^2)⁻¹ * (νs i).real univ)
    {z : ℂ} (ht : Tendsto F l (𝓝 z)) : Tendsto G l (𝓝 z) := by
  have hb : Tendsto (fun i => F i - G i) l (𝓝 0) := by
    refine squeeze_zero_norm' (.of_forall (fun i => (he i).trans_eq (mul_assoc _ _ _))) ?_
    simpa only [mul_zero] using h.growth.const_mul C
  simpa only [sub_sub_cancel, sub_zero] using ht.sub hb

def SpatialSamples (νs : ι → Measure Lab) (N : ι → ℝ) (l : Filter ι) (G : ℝ → ℂ) : Prop :=
  ∀ f, NullTest f → Tendsto (fun i =>
    latticeSum (N i) (fun X => (f X : ℂ) * labCorrelation (νs i) X 0)) l (𝓝 (∫ X, (f X : ℂ) * G X))

theorem SpatialSamples.spatialTests [∀ i, IsFiniteMeasure (νs i)] {G : ℝ → ℂ}
    (h : SpatialSamples νs N l G) (hn : SamplingScale νs N l) : SpatialTests νs l G := by
  intro f hf
  obtain ⟨D,hD,hb⟩ := packet_bound hf.smooth hf.compact
  refine hn.transfer (C := D * aliasMass) ?_ (h f hf)
  intro i
  have hi (X : ℝ) : Integrable (fun q => wave q.1 X * (f X : ℂ)) (νs i) := by
    have he := (labWave_integrable (ν := νs i) X 0).mul_const (f X : ℂ)
    simpa [labWave, wave] using he
  have hj := (spatial_packet_controlled hf (le_refl spaceWeight)).integrable
    (spaceWeight_labWeight.integrable_finite (νs i))
  have he := lattice_probe (f := fun _ X => (f X : ℂ)) (hn.pos i) (hn.zone i)
    (fun _ => continuous_ofReal.comp hf.smooth.continuous) hf.compact.isCompact
    (fun _ _ hx => by simp [image_eq_zero_of_notMem_tsupport hx]) hD (fun _ => hb) hi hj
  have he' (X : ℝ) : (f X : ℂ) * labCorrelation (νs i) X 0 =
      ∫ q, wave q.1 X * (f X : ℂ) ∂(νs i) := by
    rw [integral_mul_const, mul_comm]
    simp [labCorrelation, labWave, wave]
  simp only [he', mul_assoc (D * aliasMass)]
  exact he

end Quench
end

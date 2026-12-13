module

public import Quench.Response.EndpointLimit
public import Quench.Response.LatticeSamples

/-!
# A lattice quench with a smooth spatial cutoff

Only the spatial sampling contributes an error. To keep the signed time
endpoint sharp, we integrate each spectral mode exactly before estimating
its spatial aliases. On any bounded set of measured momenta and times, the
error after integrating over the spectrum is bounded by a constant times
the total spectral mass divided by n².
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped ComplexConjugate ContDiff

namespace Quench

def siteLoss (ν : Measure Lab) (X s : ℝ) := ∫ T in (0:ℝ)..s, labResponse ν X T

def siteProbe (X s : ℝ) (q : Lab) :=
  I * (wave q.1 X * sharp (-q.2) s - wave (-q.1) X * sharp q.2 s)

def latticeEndpoint (ν : Measure Lab) (n : ℝ) (χ : ℝ → ℝ) (y : ℝ × ℝ) :=
  latticeSum n (fun X => wave (-y.1) X * (χ X : ℂ) * siteLoss ν X y.2)

def sampledMode (n : ℝ) (χ : ℝ → ℝ) (κ p : ℝ) :=
  latticeSum n (fun X => wave (p-κ) X * (χ X : ℂ))

def sampledEndpointProbe (n : ℝ) (χ : ℝ → ℝ) (y : ℝ × ℝ) (q : Lab) :=
  I * (sampledMode n χ y.1 q.1 * sharp (-q.2) y.2 -
    sampledMode n χ y.1 (-q.1) * sharp q.2 y.2)

variable {ν : Measure Lab} {n C : ℝ} {χ : ℝ → ℝ}

theorem siteProbe_integrable [IsFiniteMeasure ν] (X s : ℝ) :
    Integrable (siteProbe X s) ν := by
  have hc : Continuous (siteProbe X s) := by
    have h₁ : Continuous (fun q : Lab => sharp (-q.2) s) :=
      sharp_continuous.comp (continuous_snd.neg.prodMk continuous_const)
    have h₂ : Continuous (fun q : Lab => sharp q.2 s) :=
      sharp_continuous.comp (continuous_snd.prodMk continuous_const)
    unfold siteProbe wave
    fun_prop
  refine (integrable_const (|s|+|s|)).mono' hc.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [siteProbe, norm_mul, norm_I, one_mul]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul,norm_wave,one_mul]
  exact add_le_add (norm_sharp _ _) (norm_sharp _ _)

theorem siteLoss_integral [IsFiniteMeasure ν] (X s : ℝ) :
    siteLoss ν X s = ∫ q, siteProbe X s q ∂ν := by
  let φ := fun q => labCurrent q X
  have hφ : Continuous (Function.uncurry φ) := by
    unfold Function.uncurry φ labCurrent labWave wave
    fun_prop
  have h (q : Lab) : (∫ T in (0:ℝ)..s, φ q T) = siteProbe X s q := by
    have hi (a : ℂ) (u : ℝ) : IntervalIntegrable (fun t => a * wave u t) volume 0 s :=
      ((wave_continuous u).intervalIntegrable _ _).const_mul a
    simp only [φ,labCurrent,labWave,map_mul,conj_wave,neg_neg,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hi _ _) (hi _ _),siteProbe,sharp]
  simpa only [h,φ,labResponse,siteLoss] using
    (interval_spectral_swap (ν := ν) hφ (fun q T => norm_labCurrent q X T) s).symm

theorem sampledEndpointProbe_eq (hn : 0 < n) (hk : HasCompactSupport χ)
    (y : ℝ × ℝ) (q : Lab) :
    latticeSum n (fun X => wave (-y.1) X * (χ X : ℂ) * siteProbe X y.2 q) =
      sampledEndpointProbe n χ y q := by
  obtain ⟨S,hS⟩ := latticeSum_finite hn hk.isCompact
  have he (g : ℝ → ℂ) (X : ℝ) (hX : X ∉ tsupport χ) :
      wave (-y.1) X * (χ X : ℂ) * g X = 0 := by simp [image_eq_zero_of_notMem_tsupport hX]
  have he' (p X : ℝ) (hX : X ∉ tsupport χ) :
      wave (p-y.1) X * (χ X : ℂ) = 0 := by simp [image_eq_zero_of_notMem_tsupport hX]
  rw [sampledEndpointProbe,sampledMode,sampledMode,hS _ (he _),hS _ (he' _),hS _ (he' _)]
  rw [mul_assoc (n:ℂ)⁻¹, mul_assoc (n:ℂ)⁻¹, ← mul_sub, mul_left_comm I,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [siteProbe,wave_sub]
  ring

theorem latticeEndpoint_integral [IsFiniteMeasure ν] (hn : 0 < n) (hk : HasCompactSupport χ)
    (y : ℝ × ℝ) :
    Integrable (sampledEndpointProbe n χ y) ν ∧
      latticeEndpoint ν n χ y = ∫ q, sampledEndpointProbe n χ y q ∂ν := by
  let F := fun q X => wave (-y.1) X * (χ X : ℂ) * siteProbe X y.2 q
  have h := latticeSum_integral (ν := ν) (F := F) hn hk.isCompact
    (fun q X hX => by simp [F, image_eq_zero_of_notMem_tsupport hX])
    (fun X => (siteProbe_integrable _ _).const_mul _)
  have he : (fun q => latticeSum n (F q)) = sampledEndpointProbe n χ y :=
    funext (sampledEndpointProbe_eq hn hk y)
  rw [he] at h
  exact ⟨h.1,by simpa only [F,integral_const_mul,← siteLoss_integral,latticeEndpoint] using h.2.symm⟩

theorem sampledMode_error (hn : 0 < n) (hc : Continuous χ) (hk : HasCompactSupport χ)
    (hC : 0 ≤ C) (hb : ∀ p, ‖packet χ p‖ ≤ C * softWeight p) {p : ℝ}
    (hp : |p| ≤ Real.pi*n) (κ : ℝ) :
    ‖sampledMode n χ κ p - packet χ (p-κ)‖ ≤
      C * (1+|κ|)^2 * (n^2)⁻¹ * aliasMass := by
  let f := fun X => wave (-κ) X * (χ X : ℂ)
  have h (u : ℝ) : packetC f u = packet χ (u-κ) := by
    rw [packetC,packet]
    apply integral_congr_ae
    exact ae_of_all _ fun X => by simp only [f,wave_sub]; ring
  have hi : Continuous f := (wave_continuous _).mul (continuous_ofReal.comp hc)
  have hj : HasCompactSupport f := (hk.comp_left (g := Complex.ofReal) ofReal_zero).mul_left
  have he : sample n f p = sampledMode n χ κ p := by
    unfold sampledMode sample
    congr 1
    funext X
    simp only [f,wave_sub]
    ring
  rw [← he,← h]
  refine sample_bound hn hp hi hj (by positivity) ?_
  intro u
  rw [h,mul_assoc]
  exact (hb _).trans (mul_le_mul_of_nonneg_left (translated_softWeight u κ) hC)

theorem sampledEndpointProbe_error (hn : 0 < n) (hc : Continuous χ) (hk : HasCompactSupport χ)
    (hC : 0 ≤ C) (hb : ∀ p, ‖packet χ p‖ ≤ C * softWeight p) {q : Lab}
    (hq : |q.1| ≤ Real.pi*n) (y : ℝ × ℝ) :
    ‖sampledEndpointProbe n χ y q - endpointProbe χ y q‖ ≤
      (2 * C * (1+|y.1|)^2 * |y.2| * aliasMass) * (n^2)⁻¹ := by
  have h (p E : ℝ) (hp : |p| ≤ Real.pi*n) :
      ‖(sampledMode n χ y.1 p - packet χ (p-y.1)) * sharp E y.2‖ ≤
        C * (1+|y.1|)^2 * (n^2)⁻¹ * aliasMass * |y.2| := by
    rw [norm_mul]
    exact mul_le_mul (sampledMode_error hn hc hk hC hb hp _) (norm_sharp _ _)
      (norm_nonneg _) ((norm_nonneg _).trans (sampledMode_error hn hc hk hC hb hp _))
  rw [sampledEndpointProbe,endpointProbe,← mul_sub,norm_mul,norm_I,one_mul,
    sub_sub_sub_comm, ← sub_mul, ← sub_mul]
  exact (norm_sub_le _ _).trans ((add_le_add (h _ _ hq)
    (h _ _ (show |-q.1| ≤ Real.pi*n by rwa [abs_neg]))).trans_eq (by ring))

theorem latticeEndpoint_error [IsFiniteMeasure ν] (hn : 0 < n)
    (hz : ∀ᵐ q ∂ν, |q.1| ≤ Real.pi*n) (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (hC : 0 ≤ C) (hb : ∀ p, ‖packet χ p‖ ≤ C * softWeight p) (y : ℝ × ℝ) :
    ‖latticeEndpoint ν n χ y - endpoint ν χ y‖ ≤
      (2 * C * (1+|y.1|)^2 * |y.2| * aliasMass) * ((n^2)⁻¹ * ν.real univ) := by
  obtain ⟨hi,he⟩ := latticeEndpoint_integral (ν := ν) hn hk y
  have hj := (endpointProbe_controlled hs hk windowWeight_le_space y).integrable
    (spaceWeight_labWeight.integrable_finite ν)
  rw [he,endpoint,← integral_sub hi hj,← mul_assoc _ ((n^2)⁻¹)]
  exact norm_integral_le_of_norm_le_const
    (hz.mono fun q hq => sampledEndpointProbe_error hn hs.continuous hk hC hb hq y)

end Quench
end

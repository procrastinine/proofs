import Kpz.Transport.LogAverageKernel
import Kpz.LaxChain.Spatial
noncomputable section
open Filter Set Real MeasureTheory Matrix
open scoped Topology
namespace Kpz.Transport
open Kpz.LaxChain (LChain LConsts)
variable {c : LConsts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem average_band_transfer (X : LChain c H) {p r S T a b g : ℝ}
    (hp : 0 < p) (hp' : p < 2) (hr : 0 < r) (hS : 0 < S) (hT : S ≤ T) (ha : 0 < a) (hab : a ≤ b)
    (hG : ∀ k ∈ Ioc a b, k^p*g ≤ ∫ t in Ioc S T, chainDeparture X k t * weight r t) :
    g*log (b/a) ≤ momentNormalizer p * (∫ u in Ioc S T, LaxChain.spatialMoment X p u * weight r u) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let ν := volume.restrict (Ioc S T)
  let f (k t : ℝ) := chainDeparture X k t * weight p k * weight r t
  have ff (k t : ℝ) : f k t = weight p k * (chainDeparture X k t * weight r t) := by dsimp [f]; ring
  have hf (k t : ℝ) : 0 ≤ f k t := mul_nonneg (mul_nonneg (LaxChain.one_sub_Ckt_nonneg X k t) (weight_nonneg p k)) (weight_nonneg r t)
  have hm : Measurable (Function.uncurry f) := by
    exact ((measurable_departure X).mul (show Measurable (fun x : ℝ × ℝ => weight p x.1) by dsimp [weight]; fun_prop)).mul
      (show Measurable (fun x : ℝ × ℝ => weight r x.2) by dsimp [weight]; fun_prop)
  let K := max 1 (c.ι/2*T^2)
  have hK : 1 ≤ K := le_max_left _ _
  have hK' : c.ι/2*T^2 ≤ K := le_max_right _ _
  let R := S^(-1-r)
  have hR : 0 < R := Real.rpow_pos_of_pos hS _
  have bound (k t : ℝ) (ht : t ∈ Ioc S T) : f k t ≤ kernelMajorant p k * (K*R) := by
    have htp := hS.trans ht.1
    have hu : chainDeparture X k t ≤ c.ι/2*T^2*k^2 := by
      refine (departure_quadratic X k t).trans ?_
      have h1 := mul_le_mul (Dk_sq_le k) (pow_le_pow_left₀ htp.le ht.2 2) (sq_nonneg _) (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left h1 (half_pos c.ι_pos).le]
    have hdep : chainDeparture X k t ≤ K*min (k^2) 2 := by
      rw [mul_min_of_nonneg _ _ (zero_le_one.trans hK)]
      apply le_min
      · exact hu.trans (mul_le_mul_of_nonneg_right hK' (sq_nonneg _))
      · exact (LaxChain.one_sub_Ckt_le_two X k t).trans (by linarith)
    have htr : weight r t ≤ R := by
      rw [weight,abs_of_pos htp]; exact Real.rpow_le_rpow_of_nonpos hS ht.1.le (by linarith)
    have hbd := mul_le_mul (mul_le_mul_of_nonneg_right hdep (weight_nonneg p k)) htr
      (weight_nonneg r t) (mul_nonneg (mul_nonneg (zero_le_one.trans hK) (le_min (sq_nonneg k) (by norm_num))) (weight_nonneg p k))
    calc _ ≤ _ := hbd
      _ = _ := by dsimp [kernelMajorant]; ring
  have hi : Integrable (Function.uncurry f) (μ.prod ν) := by
    apply ((kernelMajorant_integrable hp hp').mul_prod (integrable_const (K*R) (μ := ν))).mono' hm.aestronglyMeasurable
    have hev : ∀ᵐ z ∂μ.prod ν, z.2 ∈ Ioc S T := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hev] with z hz
    change ‖f z.1 z.2‖ ≤ _
    rw [Real.norm_of_nonneg (hf _ _)]; exact bound z.1 z.2 hz
  have htime (t : ℝ) : (∫ k, f k t ∂μ) = momentNormalizer p * (LaxChain.spatialMoment X p t * weight r t) := by
    change (∫ k in Ioi 0, (1-LaxChain.Ckt X k t) * weight p k * weight r t) = _
    rw [integral_mul_const,← LaxChain.spatialMoment_formula X hp hp' t]; ring
  have hEq : (∫ k, ∫ t, f k t ∂ν ∂μ) = momentNormalizer p*(∫ u in Ioc S T, LaxChain.spatialMoment X p u*weight r u) := by
    rw [integral_integral_swap hi]
    simp_rw [htime]
    rw [integral_const_mul]
  have hfg (k : ℝ) (hk : k ∈ Ioc a b) : g*k⁻¹ ≤ ∫ t, f k t ∂ν := by
    have hk0 := ha.trans hk.1
    simp_rw [ff]
    rw [integral_const_mul]
    have hh := mul_le_mul_of_nonneg_left (hG k hk) (weight_nonneg p k)
    refine (le_of_eq ?_).trans hh
    have he : weight p k*k^p = k⁻¹ := by rw [weight,abs_of_pos hk0,← Real.rpow_add hk0,show -1-p+p = -1 by ring,Real.rpow_neg_one]
    rw [←he]; ring
  have hiK : IntegrableOn (fun k => ∫ t, f k t ∂ν) (Ioi 0) := hi.integral_prod_left
  have hsub : Ioc a b ⊆ Ioi 0 := fun _ h => ha.trans h.1
  calc g*log (b/a) = ∫ k in Ioc a b, g*k⁻¹ := by
        rw [integral_const_mul,← intervalIntegral.integral_of_le hab,integral_inv_of_pos ha (ha.trans_le hab)]
    _ ≤ ∫ k in Ioc a b, ∫ t, f k t ∂ν := by
        have hi' : IntegrableOn (fun k : ℝ => k⁻¹) (Ioc a b) := (continuousOn_inv₀.mono (show Icc a b ⊆ ({0}:Set ℝ)ᶜ from
          fun k hk => (ha.trans_le hk.1).ne')).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        apply setIntegral_mono_on (hi'.const_mul _) (hiK.mono_set hsub) measurableSet_Ioc hfg
    _ ≤ ∫ k, ∫ t, f k t ∂ν ∂μ := setIntegral_mono_set hi.integral_prod_left
      (ae_of_all _ (fun k => integral_nonneg (hf k))) (ae_of_all _ (fun _ h => hsub h))
    _ = _ := hEq
end Kpz.Transport

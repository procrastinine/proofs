module

public import Quench.Response.WindowInversion
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# A finite spectral measure from translating compact tests

Translate a product test through arbitrary spacetime displacements and
average once against its reflection. This gives the characteristic
function of a finite measure with nonnegative density, the squared
modulus of the packet.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped ContDiff ENNReal ComplexConjugate

namespace Quench

def labProduct (f : ℝ → ℝ) (q : Lab) := packet f q.1 * packet f (-q.2)

def packetDensity (f : ℝ → ℝ) (q : Lab) := ‖labProduct f q‖^2

def productTest (f : ℝ → ℝ) (z : ℝ × ℝ) := (f z.1 : ℂ) * (f z.2 : ℂ)

variable {f : ℝ → ℝ} {μ σ : Measure Lab}

theorem labProduct_continuous (hf : Continuous f) (hk : HasCompactSupport f) :
    Continuous (labProduct f) := ((packet_continuous hf hk).comp continuous_fst).mul
      ((packet_continuous hf hk).comp continuous_snd.neg)

theorem packetDensity_continuous (hf : Continuous f) (hk : HasCompactSupport f) :
    Continuous (packetDensity f) := (labProduct_continuous hf hk).norm.pow 2

theorem labProduct_controlled (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    Controlled windowWeight (labProduct f) := by
  obtain ⟨C,hC,hb⟩ := packet_bound hf hk
  refine ⟨labProduct_continuous hf.continuous hk,C*C,fun q => ?_⟩
  simpa only [labProduct,sub_zero,abs_zero,add_zero,one_pow,mul_one] using
    window_product_bound hC hC hb hb 0 q

theorem packetDensity_integrable (hi : Integrable windowWeight μ)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    Integrable (packetDensity f) μ := by
  obtain ⟨C,hC⟩ := (labProduct_controlled hf hk).bound
  have hh := (labProduct_controlled hf hk).integrable hi
  refine (hh.norm.const_mul |C|).mono' (packetDensity_continuous hf.continuous hk).aestronglyMeasurable
    (ae_of_all _ fun q => ?_)
  rw [packetDensity,Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right ((hC q).trans
    ((mul_le_mul_of_nonneg_right (le_abs_self _) (windowWeight_positive.pos q).le).trans
      (mul_le_of_le_one_right (abs_nonneg _)
        ((windowWeight_le_space q).trans (spaceWeight_labWeight.upper q))))) (norm_nonneg _)

theorem labProduct_integral (f : ℝ → ℝ) (q : Lab) :
    (∫ z : ℝ × ℝ, labWave q z.1 z.2 * productTest f z) = labProduct f q := by
  simp only [labWave,productTest,labProduct,packet]
  rw [← integral_prod_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun z => mul_mul_mul_comm _ _ _ _

theorem labProduct_reflected (f : ℝ → ℝ) (q : Lab) (X T : ℝ) :
    (∫ z : ℝ × ℝ, labWave q (X-z.1) (T-z.2) * labProduct f q * productTest f z) =
      (packetDensity f q : ℂ) * labWave q X T := by
  calc
    _ = (labProduct f q * labWave q X T) *
        (∫ z : ℝ × ℝ, conj (labWave q z.1 z.2 * productTest f z)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun z => ?_
      simp only [labWave,productTest,map_mul,conj_ofReal,conj_wave,sub_eq_add_neg,wave_add]
      simp only [wave,neg_mul,mul_neg]
      ring
    _ = _ := by
      rw [integral_conj, labProduct_integral,mul_right_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
      rfl

theorem labProduct_average (hi : Integrable windowWeight μ)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (X T : ℝ) :
    (∫ z : ℝ × ℝ, (∫ q, labWave q (X-z.1) (T-z.2) * labProduct f q ∂μ) * productTest f z) =
      ∫ q, (packetDensity f q : ℂ) * labWave q X T ∂μ := by
  have := windowWeight_positive.finiteOnCompacts hi
  let F (z : ℝ × ℝ) (q : Lab) := labWave q (X-z.1) (T-z.2) * labProduct f q * productTest f z
  have hc := labProduct_continuous hf.continuous hk
  have h := hf.continuous
  have ha : Continuous (Function.uncurry F) := by unfold Function.uncurry F labWave wave productTest;fun_prop
  have hu : Integrable (fun t => (f t : ℂ)) volume := (h.integrable_of_hasCompactSupport hk).ofReal
  have ht : Integrable (productTest f) volume := hu.mul_prod hu
  have hj := (labProduct_controlled hf hk).integrable hi
  have hm : Integrable (Function.uncurry F) (volume.prod μ) := by
    refine (ht.norm.mul_prod hj.norm).mono' ha.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry,F,norm_mul,norm_labWave,one_mul]
    exact (mul_comm _ _).le
  calc
    _ = ∫ z, ∫ q, F z q ∂μ := by simp only [F,integral_mul_const]
    _ = ∫ q, ∫ z, F z q ∂volume ∂μ := integral_integral_swap hm
    _ = _ := by simp only [F,labProduct_reflected]

theorem EqualPackets.translated (h : EqualPackets μ σ)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (X T : ℝ) :
    (∫ q, labWave q X T * labProduct f q ∂μ) = ∫ q, labWave q X T * labProduct f q ∂σ := by
  have hs (s : ℝ) : ContDiff ℝ ∞ (fun t => f (t-s)) := hf.comp (contDiff_id.sub contDiff_const)
  have hc (s : ℝ) : HasCompactSupport (fun t => f (t-s)) := hk.comp_homeomorph (Homeomorph.subRight s)
  simpa only [packet_translate, labWave,labProduct, mul_mul_mul_comm (wave _ X) (packet _ _)]
    using h _ _ (hs X) (hc X) (hs T) (hc T)

theorem EqualPackets.average (h : EqualPackets μ σ)
    (hi : Integrable windowWeight μ) (hj : Integrable windowWeight σ)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (X T : ℝ) :
    (∫ q, (packetDensity f q : ℂ) * labWave q X T ∂μ) =
      ∫ q, (packetDensity f q : ℂ) * labWave q X T ∂σ := by
  rw [← labProduct_average hi hf hk,← labProduct_average hj hf hk]
  simp only [h.translated hf hk]

theorem labWave_dual (L : StrongDual ℝ Lab) (q : Lab) :
    exp ((L q:ℂ)*I) = labWave q (L (1,0)) (-L (0,1)) := by
  have he : L q = q.1 * L (1,0) + q.2 * L (0,1) := by
    calc
      _ = L (q.1 • ((1,0) : Lab) + q.2 • ((0,1) : Lab)) := by simp
      _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [labWave,wave,wave,← Complex.exp_add,neg_mul_neg,he,Complex.ofReal_add,add_mul]

theorem EqualPackets.density (h : EqualPackets μ σ)
    (hi : Integrable windowWeight μ) (hj : Integrable windowWeight σ)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    μ.withDensity (fun q => ENNReal.ofReal (packetDensity f q)) =
      σ.withDensity (fun q => ENNReal.ofReal (packetDensity f q)) := by
  have hm := (packetDensity_continuous hf.continuous hk).measurable.ennreal_ofReal
  have : IsFiniteMeasure (μ.withDensity (fun q => ENNReal.ofReal (packetDensity f q))) :=
    isFiniteMeasure_withDensity (packetDensity_integrable hi hf hk).lintegral_lt_top.ne
  have : IsFiniteMeasure (σ.withDensity (fun q => ENNReal.ofReal (packetDensity f q))) :=
    isFiniteMeasure_withDensity (packetDensity_integrable hj hf hk).lintegral_lt_top.ne
  apply Measure.ext_of_charFunDual
  ext1 L
  rw [charFunDual_apply,charFunDual_apply,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hp (q : Lab) : 0 ≤ packetDensity f q := sq_nonneg _
  simp only [ENNReal.toReal_ofReal (hp _), labWave_dual,real_smul]
  exact h.average hi hj hf hk _ _

end Quench
end

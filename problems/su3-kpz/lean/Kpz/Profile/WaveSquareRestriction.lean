module

public import Kpz.Profile.WaveSquareArc
public import Kpz.Profile.WaveSquareContinuation

/-!
# Restriction of the Hilbert--Schmidt integral to two short arcs

The numerator of the difference kernel vanishes on the diagonal. On a
pair of arcs of angular radius r, recovering that numerator introduces
a factor r, cancelling the two changes of measure in the squared norm.
-/

@[expose] public section

noncomputable section

open Real Set Metric MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square

namespace Box

variable {Y : ℝ × ℝ → ℂ} {r s : ℝ}

def energy (Y : ℝ × ℝ → ℂ) (s : ℝ) : ℝ :=
  ∫ p in (Ioc (-s) s ×ˢ Ioc (-s) s), ‖Y p‖^2 ∂(volume.prod volume)

private lemma finite (h : Continuous Y) (s : ℝ) :
    IntegrableOn (fun p => ‖Y p‖^2) (Ioc (-s) s ×ˢ Ioc (-s) s) (volume.prod volume) :=
  ((h.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma mono (h : Continuous Y) (hs : r ≤ s) : energy Y r ≤ energy Y s := by
  have hm : Ioc (-r) r ⊆ Ioc (-s) s := Ioc_subset_Ioc (neg_le_neg hs) hs
  exact setIntegral_mono_set (finite h _) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Set.prod_mono hm hm).eventuallySubset

private lemma iterated (h : Continuous Y) (hs : 0 ≤ s) :
    energy Y s = ∫ x in -s..s, ∫ y in -s..s, ‖Y (x,y)‖^2 := by
  unfold energy
  simp_rw [intervalIntegral.integral_of_le (neg_le_self hs)]
  exact setIntegral_prod _ (finite h _)

def rescale (r : ℝ) (Y : ℝ × ℝ → ℂ) (p : ℝ × ℝ) := Y (r*p.1, r*p.2)

lemma continuous (r : ℝ) (h : Continuous Y) : Continuous (rescale r Y) := by
  unfold rescale
  fun_prop

theorem scale (h : Continuous Y) (hr : 0 < r) :
    r^2 * energy (rescale r Y) 1 = energy Y r := by
  rw [iterated (continuous r h) zero_le_one,iterated h hr.le]
  have inner (x : ℝ) : (∫ y in (-1:ℝ)..1, ‖rescale r Y (x,y)‖^2) =
      r⁻¹ * ∫ y in -r..r, ‖Y (r*x,y)‖^2 := by
    simpa only [rescale,mul_neg_one,mul_one,smul_eq_mul] using
      intervalIntegral.integral_comp_mul_left (a:=(-1:ℝ)) (b:=1)
        (fun y => ‖Y (r*x,y)‖^2) hr.ne'
  have outer := intervalIntegral.integral_comp_mul_left (a:=(-1:ℝ)) (b:=1)
    (fun x => ∫ y in -r..r, ‖Y (x,y)‖^2) hr.ne'
  simp only [mul_neg_one,mul_one,smul_eq_mul] at outer
  simp_rw [inner]
  rw [intervalIntegral.integral_const_mul,outer]
  field_simp

end Box

/-- The angular kernel is written with respect to normalized Haar measure
in both variables. Its norm is bounded by the Hilbert--Schmidt norm y. -/
structure Spectrum (F : ℂ × ℂ → ℂ) (Y : ℝ × ℝ → ℂ) (y : ℝ) : Prop where
  continuous : Continuous Y
  energy : Box.energy Y π ≤ (2*π*y)^2
  read : ∀ a b : ℝ, 2 * spectral 1 b * coordinates 1 F (a,b) =
    (spectral 1 b - spectral 1 a) * Y (a,b)

namespace Spectrum

variable {F : ℂ × ℂ → ℂ} {Y : ℝ × ℝ → ℂ} {y r : ℝ}

private lemma unit (b : ℝ) : ‖spectral 1 b‖ = 1 := by
  simp [spectral,Complex.norm_exp_I_mul_ofReal]

private lemma chord (b : ℝ) : ‖spectral 1 b - (-1)‖ ≤ |b| := by
  simpa only [spectral,Complex.ofReal_one,mul_one,neg_sub_neg,norm_sub_rev,
    Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x:=b)

private lemma in_arc (h : Spectrum F Y y) {a b : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) :
    ‖coordinates 1 F (a,b)‖ ≤ r * ‖Y (a,b)‖ := by
  have hg : ‖spectral 1 b - spectral 1 a‖ ≤ 2*r := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (-1) _).trans ?_
    rw [norm_sub_rev (-1)]
    exact (add_le_add ((chord b).trans hb) ((chord a).trans ha)).trans_eq (by ring)
  have he := congrArg norm (h.read a b)
  rw [norm_mul,norm_mul,norm_mul,unit,mul_one,Complex.norm_ofNat] at he
  linarith only [he,mul_le_mul_of_nonneg_right hg (norm_nonneg (Y (a,b)))]

lemma restriction (h : Spectrum F Y y) (hr : 0 < r) (hr' : r ≤ π)
    (ha : DifferentiableOn ℂ (coordinates r F) (closedBall 0 2)) :
    arcEnergy (coordinates r F) ≤ (2*π*y)^2 := by
  have hc : ContinuousOn (arcNorm (coordinates r F)) (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) := by
    apply (ha.continuousOn.comp (show ContinuousOn
      (fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) _ by fun_prop) _).norm
    intro p hp
    simp only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Complex.norm_real,
      Real.norm_eq_abs]
    exact ⟨(abs_le.mpr hp.1).trans (by norm_num),(abs_le.mpr hp.2).trans (by norm_num)⟩
  have hi : IntegrableOn (fun p => arcNorm (coordinates r F) p ^ 2)
      (Ioc (-1:ℝ) 1 ×ˢ Ioc (-1:ℝ) 1) (volume.prod volume) :=
    ((hc.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  apply le_trans _ ((Box.mono h.continuous hr').trans h.energy)
  rw [← Box.scale h.continuous hr,arcEnergy,arcMeasure,Measure.prod_restrict,Box.energy,
    ← integral_const_mul]
  have hj := Box.finite (Box.continuous r h.continuous) 1
  apply setIntegral_mono_on hi (hj.const_mul _) (measurableSet_Ioc.prod measurableSet_Ioc)
  intro p hp
  have he (a : ℝ) (hz : a ∈ Ioc (-1:ℝ) 1) : |r*a| ≤ r := by
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_le.mpr (Ioc_subset_Icc_self hz))
  have hg := h.in_arc (he _ hp.1) (he _ hp.2)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  simpa only [Box.rescale,arcNorm,coordinates,spectral,Complex.ofReal_mul,
    Complex.ofReal_one,mul_one,mul_assoc] using hg

end Spectrum

end Kpz.Profile.UniformColour.Certificate.Square

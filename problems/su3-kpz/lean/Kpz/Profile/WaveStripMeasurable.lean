module

public import Kpz.Profile.WaveStripLog

/-!
# Joint measurability of the analytic phases

Real difference quotients and integrals along rectangles choose a
measurable lifted phase for every strip path. In a spectral law, the
version can be set equal to one on a common exceptional set.
-/
@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Set Metric
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Profile.Cut

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {v : ℝ → Lp ℂ 2 μ}

lemma strip_setIntegral {a b : X → ℝ} {g : X × ℝ → ℂ}
    (ha : Measurable a) (hb : Measurable b) (hg : Measurable g) :
    Measurable fun x => ∫ t in Ioc (a x) (b x), g (x,t) := by
  let A : Set (X × ℝ) := {p | a p.1 < p.2 ∧ p.2 ≤ b p.1}
  have hm : MeasurableSet A :=
    (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  have he (x : X) : (fun t => A.indicator g (x,t)) =
      (Ioc (a x) (b x)).indicator (fun t => g (x,t)) := by
    funext t
    by_cases h : t ∈ Ioc (a x) (b x)
    · exact (indicator_of_mem (show (x,t) ∈ A from h) _).trans (indicator_of_mem h (fun t => g (x,t))).symm
    exact (indicator_of_notMem (show (x,t) ∉ A from h) _).trans (indicator_of_notMem h (fun t => g (x,t))).symm
  have h : Measurable (fun x => ∫ t, A.indicator g (x,t)) :=
    (hg.indicator hm).stronglyMeasurable.integral_prod_right'.measurable
  simp_rw [he,integral_indicator measurableSet_Ioc] at h
  exact h

lemma strip_integral {a b : X → ℝ} {g : X × ℝ → ℂ}
    (ha : Measurable a) (hb : Measurable b) (hg : Measurable g) :
    Measurable fun x => ∫ t in a x..b x, g (x,t) :=
  (strip_setIntegral ha hb hg).sub (strip_setIntegral hb ha hg)

lemma strip_wedge {g : ℂ × X → ℂ} (hg : Measurable g) :
    Measurable fun p : ℂ × X => wedgeIntegral 0 p.1 (fun w => g (w,p.2)) := by
  simp only [wedgeIntegral,zero_re,zero_im,ofReal_zero,zero_mul,add_zero]
  have hh : Measurable (fun p : (ℂ × X) × ℝ => g ((p.2:ℂ),p.1.2)) :=
    hg.comp (measurable_snd.complex_ofReal.prodMk (measurable_snd.comp measurable_fst))
  have hv : Measurable (fun p : (ℂ × X) × ℝ =>
      g ((p.1.1.re:ℂ)+(p.2:ℂ)*I,p.1.2)) := by
    apply hg.comp
    fun_prop
  exact (strip_integral measurable_const (measurable_re.comp measurable_fst) hh).add
    ((measurable_const (a := I)).smul (strip_integral (measurable_const (a := (0:ℝ)))
      (measurable_im.comp measurable_fst) hv))

lemma strip_derivative {g : ℂ × X → ℂ} (hg : Measurable g) :
    Measurable fun p : ℂ × X => pathDerivative (fun z => g (z,p.2)) p.1 := by
  let D (n : ℕ) (p : ℂ × X) :=
    (quotientStep n)⁻¹ • (g (p.1 + quotientStep n,p.2) - g p)
  have h (n : ℕ) : StronglyMeasurable (D n) :=
    ((measurable_const (a := (quotientStep n)⁻¹)).smul ((hg.comp ((measurable_fst.add (measurable_const (a := quotientStep n))).prodMk
      measurable_snd)).sub hg)).stronglyMeasurable
  exact (StronglyMeasurable.limUnder h).measurable

theorem measurable_stripPhase {g : ℂ × X → ℂ} (hg : Measurable g) :
    Measurable fun p : ℂ × X => stripPhase (fun z => g (z,p.2)) p.1 :=
  measurable_const.mul ((hg.comp (measurable_const.prodMk measurable_snd)).clog.add
    (strip_wedge ((strip_derivative hg).div hg)))

theorem measurable_stripPhases {ι : Type*} [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] (g : ι → ℂ × X → ℂ) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun p : X × (ι × ℂ) =>
      stripPhase (fun z => g p.2.1 (z,p.1)) p.2.2) := by
  have h : Measurable (fun w : ι × (ℂ × X) =>
      stripPhase (fun z => g w.1 (z,w.2.2)) w.2.1) :=
    measurable_from_prod_countable_right fun i => measurable_stripPhase (hg i)
  exact h.comp ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).prodMk measurable_fst))

namespace AnalyticVersion

variable (V : AnalyticVersion v strip)

theorem phase_ae (hu : ∀ r : ℚ, ∀ᵐ x ∂μ, ‖v r x‖ = 1) :
    ∀ᵐ x ∂μ, PhasePath (fun z => V.path (z,x)) := by
  filter_upwards [V.analytic_path,ae_all_iff.mpr hu,
    ae_all_iff.mpr fun r : ℚ => V.version _ (strip_real r)] with x hx hx' hx''
  refine phase_path hx fun r => ?_
  rw [← hx'' r,V.real _ (strip_real _)]
  exact hx' r


theorem phase_version (V : AnalyticVersion v strip)
    (hu : ∀ r : ℚ, ∀ᵐ x ∂μ, ‖v r x‖ = 1) :
    ∃ W : AnalyticVersion v strip, ∀ x, PhasePath (fun z => W.path (z,x)) := by
  classical
  obtain ⟨A,hA,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp (V.phase_ae hu))
  let g (p : ℂ × X) := if p.2 ∈ A then 1 else V.path p
  have hg (x : X) : PhasePath (fun z => g (z,x)) := by
    by_cases h : x ∈ A
    · simp only [g,ite_eq_left h]
      exact phase_path analyticOnNhd_const (fun _ => norm_one)
    simp only [g,ite_eq_right h]
    exact Classical.byContradiction (fun h' => h (hA h'))
  refine ⟨⟨V.value,g,V.analytic,V.real,
    Measurable.ite (hm.preimage measurable_snd) measurable_const V.measurable,
    fun z hz => (V.version z hz).trans ?_,ae_of_all _ (fun x => (hg x).analytic)⟩,hg⟩
  have h : ∀ᵐ x ∂μ, x ∉ A := by simpa [ae_iff] using hn
  filter_upwards [h] with x hx
  simp [g,hx]

end AnalyticVersion
end Kpz.Profile.Cut

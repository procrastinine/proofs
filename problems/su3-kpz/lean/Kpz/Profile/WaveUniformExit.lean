module

public import Kpz.Profile.WaveUniformCut
public import Kpz.Profile.WaveUniformLarge
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A pathwise exit bound on a momentum band

Crossing a band costs at least its width in total variation while the
path is inside that band. The cost remains valid if the path revisits
either endpoint many times.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

open MeasureTheory
open scoped ENNReal

namespace Clock

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {d h M e a : ℝ}

/-- The two endpoints of the final traverse of a band before a
first exit. No monotonicity of the path is required. -/
theorem traverse {f : ℝ → ℝ} (hc : Continuous f)
    (hm : 0 < M) (h₀ : f 0 ≤ M/2) (hh : 0 ≤ h) (h₁ : M ≤ f h) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ v ∧ v ≤ h ∧ f u = M/2 ∧ f v = M ∧
      ∀ t ∈ Icc u v, f t ∈ Icc (M/2) M := by
  have he : (Icc 0 h ∩ f ⁻¹' Ici M).Nonempty := ⟨h,⟨hh,le_rfl⟩, h₁⟩
  obtain ⟨v,⟨⟨hv₀,hv⟩,hv'⟩,hvmin⟩ :=
    (isCompact_Icc.inter_right (isClosed_Ici.preimage hc)).exists_isLeast he
  have hv' : M ≤ f v := hv'
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hv₀ hc.continuousOn
    (show M ∈ Icc (f 0) (f v) from ⟨by linarith only [h₀,hm],hv'⟩)
  have ht₁ := hvmin (show t ∈ Icc 0 h ∩ f ⁻¹' Ici M from
    ⟨⟨ht.1,ht.2.trans hv⟩,ht'.ge⟩)
  have he' : f v = M := (le_antisymm ht₁ ht.2) ▸ ht'
  have hh' : (Icc 0 v ∩ f ⁻¹' Iic (M/2)).Nonempty := ⟨0,⟨le_rfl,hv₀⟩,h₀⟩
  obtain ⟨u,⟨⟨hu₀,hu⟩,hu'⟩,humax⟩ :=
    (isCompact_Icc.inter_right (isClosed_Iic.preimage hc)).exists_isGreatest hh'
  have hu' : f u ≤ M/2 := hu'
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc hu hc.continuousOn
    (show M/2 ∈ Icc (f u) (f v) from ⟨hu',by linarith only [he',hm]⟩)
  have hr₁ := humax (show r ∈ Icc 0 v ∩ f ⁻¹' Iic (M/2) from
    ⟨⟨hu₀.trans hr.1,hr.2⟩,hr'.le⟩)
  have hu₂ : f u = M/2 := (le_antisymm hr₁ hr.1) ▸ hr'
  refine ⟨u,v,hu₀,hu,hv,hu₂,he',?_⟩
  intro z hz
  have hz₀ := hu₀.trans hz.1
  constructor
  · by_contra! h
    have hz' := humax (show z ∈ Icc 0 v ∩ f ⁻¹' Iic (M/2) from
      ⟨⟨hz₀,hz.2⟩,h.le⟩)
    exact h.not_ge ((le_antisymm hz' hz.1) ▸ hu₂.ge)
  · by_contra! h'
    have hz' := hvmin (show z ∈ Icc 0 h ∩ f ⁻¹' Ici M from
      ⟨⟨hz₀,hz.2.trans hv⟩,h'.le⟩)
    exact h'.not_ge ((le_antisymm hz.2 hz') ▸ he'.le)

/-- The integral form of the path derivative. -/
structure Primitive (f g : ℝ → ℝ) : Prop where
  continuous : Continuous f
  localInt : ∀ u v : ℝ, IntegrableOn g (Icc u v)
  change : ∀ u v : ℝ, u ≤ v → f v - f u = ∫ t in Icc u v, g t

def shell (M : ℝ) (f g : ℝ → ℝ) (t : ℝ) :=
  if |f t| ∈ Icc (M/2) M then |g t| else 0

lemma shell_nonneg (M : ℝ) (f g : ℝ → ℝ) (t : ℝ) : 0 ≤ shell M f g t := by
  unfold shell
  split <;> simp

theorem exit {f g : ℝ → ℝ} (hp : Primitive f g) (hm : 0 < M) (h₀ : |f 0| ≤ M/2)
    (ht : ∃ t ∈ Icc 0 h, M < |f t|) (hi : IntegrableOn (shell M f g) (Icc 0 h)) :
    M/2 ≤ ∫ t in Icc 0 h, shell M f g t := by
  obtain ⟨s,hs,hs'⟩ := ht
  obtain ⟨u,v,hu,huv,hv,he,he',hh⟩ := traverse hp.continuous.abs hm h₀ hs.1 hs'.le
  have h₁ : M/2 ≤ |f v - f u| := by
    linarith only [he,he',abs_sub_abs_le_abs_sub (f v) (f u)]
  rw [hp.change u v huv,← Real.norm_eq_abs] at h₁
  refine (h₁.trans (norm_integral_le_integral_norm _)).trans ?_
  have h₂ : ∫ t in Icc u v, ‖g t‖ = ∫ t in Icc u v, shell M f g t := by
    refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
    rw [shell,ite_eq_left (hh t ht),Real.norm_eq_abs]
  rw [h₂]
  exact setIntegral_mono_set hi (.of_forall fun _ => shell_nonneg _ _ _ _)
    (.of_forall (Icc_subset_Icc hu (hv.trans hs.2)))

def deficit (M e : ℝ) (f g r s : ℝ → ℝ) (t : ℝ) :=
  if |f t| ≤ M then |r t-g t|/e + |s t| else 0

lemma deficit_nonneg (M : ℝ) (he : 0 < e) (f g r s : ℝ → ℝ) (t : ℝ) :
    0 ≤ deficit M e f g r s t := by
  unfold deficit
  split <;> positivity

private lemma short_change {f g q : ℝ → ℝ} (hp : Primitive f g)
    (hq : IntegrableOn q (Icc 0 e)) (hq' : 0 ≤ q)
    (hb : ∀ t ∈ Icc 0 e, |g t| ≤ q t) {t : ℝ} (ht : t ∈ Icc 0 e) :
    |f t - f 0| ≤ ∫ u in Icc 0 e, q u := by
  rw [hp.change _ _ ht.1,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hs : Icc (0:ℝ) t ⊆ Icc 0 e := Icc_subset_Icc le_rfl ht.2
  refine (setIntegral_mono_on (hp.localInt 0 t).norm (hq.mono_set hs) measurableSet_Icc
    (fun u hu => by rw [Real.norm_eq_abs]; exact hb u (hs hu))).trans ?_
  exact setIntegral_mono_set hq (.of_forall hq') (.of_forall hs)

/-- Each finite difference with step between half and all of the
smoothing width is controlled by the same pathwise error. -/
theorem local_slope {f g r s : ℝ → ℝ} (hp : Primitive f g) (hr : Primitive r s)
    (he : 0 < e) (ha : a ∈ Icc (e/2) e) (hf : ∀ t ∈ Icc 0 e, |f t| ≤ M)
    (hi : IntegrableOn (deficit M e f g r s) (Icc 0 e)) :
    |(f a - f 0)/a - g 0| ≤ e * deficit M e f g r s 0 +
      3 * ∫ t in Icc 0 e, deficit M e f g r s t := by
  let q := deficit M e f g r s
  let B := ∫ t in Icc 0 e, q t
  have hn : 0 ≤ q := fun t => deficit_nonneg M he f g r s t
  have hb : 0 ≤ B := integral_nonneg hn
  have ha₀ : 0 < a := (half_pos he).trans_le ha.1
  have hs : Icc (0:ℝ) a ⊆ Icc 0 e := Icc_subset_Icc le_rfl ha.2
  have hq : ∀ t ∈ Icc 0 e, |s t| ≤ q t := by
    intro t ht
    unfold q deficit
    rw [ite_eq_left (hf t ht)]
    exact le_add_of_nonneg_left (by positivity)
  have hg : ∀ t ∈ Icc 0 e, |r t-g t| ≤ e*q t := by
    intro t ht
    unfold q deficit
    rw [ite_eq_left (hf t ht),mul_add,mul_div_cancel₀ _ he.ne']
    exact le_add_of_nonneg_right (by positivity)
  have hx : |f a - f 0 - a*r 0| ≤ e*B + a*B := by
    rw [hp.change 0 a ha₀.le]
    have hc : IntegrableOn (fun _ : ℝ => r 0) (Icc 0 a) := integrableOn_const
      isCompact_Icc.measure_lt_top.ne
    have hu : IntegrableOn (fun _ : ℝ => B) (Icc 0 a) := integrableOn_const
      isCompact_Icc.measure_lt_top.ne
    have ht : ∫ t in Icc 0 a, (g t-r 0) = (∫ t in Icc 0 a, g t) - a*r 0 := by
      rw [integral_sub (hp.localInt _ _) hc,setIntegral_const,Real.volume_real_Icc,
        sub_zero,max_eq_left ha₀.le,smul_eq_mul]
    rw [← ht,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on ((hp.localInt _ _).sub hc).norm
      (((hi.mono_set hs).const_mul e).add hu) measurableSet_Icc ?_).trans ?_
    · intro t ht
      rw [Real.norm_eq_abs]
      exact (abs_sub_le _ (r t) _).trans (add_le_add
        ((abs_sub_comm _ _).le.trans (hg t (hs ht))) (short_change hr hi hn hq (hs ht)))
    · simp only [Pi.add_apply]
      rw [integral_add ((hi.mono_set hs).const_mul e) hu,integral_const_mul,
        setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left ha₀.le,smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hi (.of_forall hn) (.of_forall hs)) he.le) le_rfl
  refine (abs_sub_le _ (r 0) _).trans ?_
  rw [add_comm]
  refine add_le_add (hg 0 ⟨le_rfl,he.le⟩) ?_
  rw [div_sub' ha₀.ne',abs_div,abs_of_pos ha₀,div_le_iff₀ ha₀]
  change |f a - f 0 - a*r 0| ≤ 3*B*a
  linarith only [hx,mul_le_mul_of_nonneg_right ha.1 hb]

end Clock

end Kpz.Profile.UniformColour.Certificate

module

public import Kpz.Profile.WavePhaseBeta
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The two-line density

The relative squared distance of two points is a number `a` in
`(0,1]`. In dimension `m+1`, the density relative to two independent
invariant lines is `a / (1 - (1-a) t)^(m+1)`, where `t` is their
overlap. The moment formula for one line proves the normalization
by summing a geometric series.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Kpz.Profile.PhaseWord

open scoped ENNReal

def pairKernel (m : ℕ) (a t : ℝ) := a / (1 - (1-a)*t)^(m+1)

variable {m : ℕ} {a t : ℝ}

lemma kernel_measurable (m : ℕ) (a : ℝ) : Measurable (pairKernel m a) := by
  unfold pairKernel
  fun_prop

lemma kernel_denominator (ha : a ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    a ≤ 1 - (1-a)*t := by
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr ha.2) ht.2]

lemma kernel_positive (m : ℕ) (ha : a ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < pairKernel m a t :=
  div_pos ha.1 (pow_pos (ha.1.trans_le (kernel_denominator ha ht)) _)

lemma kernel_bound (m : ℕ) (ha : a ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    pairKernel m a t ≤ a⁻¹^m := by
  have hp := ha.1
  refine (div_le_div_of_nonneg_left hp.le (pow_pos hp (m+1))
    (pow_le_pow_left₀ hp.le (kernel_denominator ha ht) _)).trans_eq ?_
  rw [inv_pow,pow_succ]
  field_simp

lemma kernel_away (m : ℕ) (ha : a ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) (he : δ ≤ 1-t) :
    pairKernel m a t ≤ a / δ^(m+1) := by
  have hx : δ ≤ 1-(1-a)*t := by linarith only [he,mul_nonneg ha.1.le ht.1]
  exact div_le_div_of_nonneg_left ha.1.le (pow_pos hδ _) (pow_le_pow_left₀ hδ.le hx _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}

lemma kernel_integrable (m : ℕ) (ha : a ∈ Ioc (0:ℝ) 1) (hf : Measurable f)
    (hs : ∀ᵐ ω ∂μ, f ω ∈ Icc (0:ℝ) 1) :
    Integrable (fun ω => pairKernel m a (f ω)) μ := by
  refine (integrable_const (a⁻¹^m)).mono' ((kernel_measurable m a).comp hf).aestronglyMeasurable ?_
  filter_upwards [hs] with ω hω
  rw [Real.norm_of_nonneg (kernel_positive m ha hω).le]
  exact kernel_bound m ha hω

theorem kernel_mass (ha : a ∈ Ioc (0:ℝ) 1) (hf : Measurable f)
    (hs : ∀ᵐ ω ∂μ, f ω ∈ Icc (0:ℝ) 1)
    (hm : ∀ n : ℕ, (∫ ω, f ω ^ n ∂μ) = ((n+m).choose m : ℝ)⁻¹) :
    (∫⁻ ω, ENNReal.ofReal (pairKernel m a (f ω)) ∂μ) = 1 := by
  have hp := ha.1
  have hr := sub_nonneg.mpr ha.2
  have hl : 1-a < 1 := sub_lt_self _ hp
  let F := fun (n : ℕ) (ω : Ω) => ((n+m).choose m : ℝ) * ((1-a)*f ω)^n
  let C := fun n : ℕ => ((n+m).choose m : ℝ) * (1-a)^n
  have hg : Summable C := (hasSum_choose_mul_geometric_of_norm_lt_one m
    (show ‖1-a‖ < 1 by rwa [Real.norm_of_nonneg hr])).summable
  have he : HasSum (fun n => ∫ ω, F n ω ∂μ)
      (∫ ω, 1 / (1-(1-a)*f ω)^(m+1) ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (fun n _ => C n)
      (fun n => by unfold F; fun_prop) ?_ (ae_of_all _ fun _ => hg) (integrable_const _) ?_
    · intro n
      filter_upwards [hs] with ω hω
      have hx := mul_nonneg hr hω.1
      unfold F C
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx (mul_le_of_le_one_right hr hω.2) _) (by positivity)
    · filter_upwards [hs] with ω hω
      apply hasSum_choose_mul_geometric_of_norm_lt_one m
      rw [Real.norm_of_nonneg (mul_nonneg hr hω.1)]
      exact (mul_le_of_le_one_right hr hω.2).trans_lt hl
  have hgeom : HasSum (fun n => ∫ ω, F n ω ∂μ) (1-(1-a))⁻¹ := by
    refine (hasSum_geometric_of_lt_one hr hl).congr_fun ?_
    intro n
    unfold F
    simp only [mul_pow,integral_const_mul,hm]
    have hp' : 0 < ((n+m).choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_left m n)
    field_simp
  rw [← ofReal_integral_eq_lintegral_ofReal (kernel_integrable m ha hf hs)
    (hs.mono fun _ hω => (kernel_positive m ha hω).le)]
  unfold pairKernel
  simp_rw [div_eq_mul_one_div a]
  rw [integral_const_mul,he.unique hgeom,sub_sub_cancel,mul_inv_cancel₀ hp.ne',
    ENNReal.ofReal_one]

variable {κ : Ω × Ω → ℝ≥0∞}

lemma density_fst (hk : Measurable κ)
    (h : ∀ᵐ x ∂μ, (∫⁻ y, κ (x,y) ∂μ) = 1) :
    MeasurePreserving Prod.fst ((μ.prod μ).withDensity κ) μ := by
  refine ⟨measurable_fst,?_⟩
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply κ (measurable_fst hs),
    ← Set.prod_univ,setLIntegral_prod _ hk.aemeasurable,Measure.restrict_univ]
  exact (lintegral_congr_ae (ae_restrict_of_ae h)).trans (by simp)

lemma density_snd (hk : Measurable κ)
    (h : ∀ᵐ y ∂μ, (∫⁻ x, κ (x,y) ∂μ) = 1) :
    MeasurePreserving Prod.snd ((μ.prod μ).withDensity κ) μ := by
  refine ⟨measurable_snd,?_⟩
  ext s hs
  rw [Measure.map_apply measurable_snd hs, withDensity_apply κ (measurable_snd hs),
    ← Set.univ_prod,setLIntegral_prod_symm _ hk.aemeasurable,Measure.restrict_univ]
  exact (lintegral_congr_ae (ae_restrict_of_ae h)).trans (by simp)

lemma density_set_le {g : Ω → ℝ≥0∞} {s : Set Ω} (hs : MeasurableSet s)
    {D : ℝ} (hd : 0 ≤ D) (h : ∀ᵐ ω ∂μ, ω ∈ s → g ω ≤ ENNReal.ofReal D) :
    (μ.withDensity g).real s ≤ D * μ.real s := by
  have he : (μ.withDensity g) s ≤ ENNReal.ofReal D * μ s := by
    rw [withDensity_apply g hs]
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal D) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_of_ae h,ae_restrict_mem hs] with ω hω hmem
      exact hω hmem
    · rw [lintegral_const,Measure.restrict_apply_univ]
  have hh := ENNReal.toReal_mono (by finiteness) he
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hd] at hh

end Kpz.Profile.PhaseWord

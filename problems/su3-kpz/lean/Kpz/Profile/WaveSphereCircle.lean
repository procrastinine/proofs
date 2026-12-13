module

public import Kpz.Profile.WaveSphereExit

/-!
# From averaged energy to simultaneous bounds over the spectral disk

A single energy estimate integrated over the circle of radius twelve
controls all evaluations on the smaller disk of radius ten.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator ProbabilityTheory

namespace Kpz.Profile.Sphere

open Steps Kpz.Profile.Sphere.Dyadic

lemma CompactObservable.precomp {Ω Ω' E : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} [MeasurableSpace E] [TopologicalSpace E]
    {f : Ω → E} (hf : CompactObservable m f) {g : Ω' → Ω} (hg : @Measurable _ _ m' m g) :
    CompactObservable m' (fun ω => f (g ω)) := by
  obtain ⟨K,hK,hk⟩ := hf.bound
  exact ⟨hf.measurable.comp hg,K,hK,fun ω => hk _⟩

namespace Dyadic

open Metric

def angle : Measure ℝ :=
  ENNReal.ofReal ((2*π)⁻¹) • volume.restrict (Ioc 0 (2*π))

instance : IsProbabilityMeasure angle where
  measure_univ := by
    rw [angle,_root_.smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,
      sub_zero,smul_eq_mul,← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ Real.two_pi_pos.ne',ENNReal.ofReal_one]

def point (θ : ℝ) := circleMap 1 12 θ

lemma point_norm (θ : ℝ) : ‖point θ-1‖ = 12 := by
  rw [point,← dist_eq_norm,← mem_sphere]
  exact circleMap_mem_sphere _ (by norm_num) _

lemma point_mem (θ : ℝ) : point θ ∈ disk 15 := by
  rw [mem_disk,point_norm]
  norm_num

lemma point_bound (θ : ℝ) : ‖point θ-1‖ ≤ 14 :=
  (point_norm _).le.trans (by norm_num)

theorem circle_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → E} (hF : Hol 15 F) {q : ℂ} (hq : ‖q-1‖ ≤ 10) :
    F q = ∫ θ, ((point θ - 1)/(point θ-q)) • F (point θ) ∂angle := by
  have hd : DiffContOnCl ℂ F (ball 1 |(12:ℝ)|) := by
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 12)]
    refine DifferentiableOn.diffContOnCl fun _ hz =>
      (hF _ (closedBall_subset_ball (by norm_num : (12:ℝ) < 15)
        (closure_ball_subset_closedBall hz))).differentiableWithinAt
  have hh : q ∈ ball 1 |(12:ℝ)| := by
    rw [mem_ball,dist_eq_norm,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 12)]
    linarith
  have he := hd.circleAverage_smul_div hh
  rw [circleAverage_def,intervalIntegral.integral_of_le Real.two_pi_pos.le] at he
  rw [angle,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]
  exact he.symm

theorem circle_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → E} (hF : Hol 15 F) {q : ℂ} (hq : ‖q-1‖ ≤ 10)
    {Y : ℝ → ℝ} (hY : Integrable Y angle) (he : ∀ θ, ‖F (point θ)‖^2 ≤ Y θ)
    {δ : ℝ} (hd : 0 < δ) (hb : (∫ θ, Y θ ∂angle) ≤ δ^2) : ‖F q‖ ≤ 6*δ := by
  let g := fun θ => ((point θ - 1)/(point θ-q)) • F (point θ)
  have hx : ∀ θ, δ * ‖g θ‖ ≤ 3*(δ^2 + Y θ) := by
    intro θ
    have hl : 2 ≤ ‖point θ-q‖ := by
      have h := norm_sub_norm_le (point θ-1) (q-1)
      rw [point_norm,sub_sub_sub_cancel_right] at h
      linarith
    have hd' : 0 < ‖point θ-q‖ := by linarith
    have hw : ‖(point θ-1)/(point θ-q)‖ ≤ 6 := by
      rw [norm_div,point_norm,div_le_iff₀ hd']
      linarith
    unfold g
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) hd.le).trans ?_
    nlinarith [sq_nonneg (δ-‖F (point θ)‖),he θ]
  have hi := integral_mono_of_nonneg (μ := angle)
    (Eventually.of_forall fun θ => mul_nonneg hd.le (norm_nonneg (g θ)))
    (((integrable_const (δ^2)).add hY).const_mul 3) (Eventually.of_forall hx)
  rw [integral_const_mul,integral_const_mul,integral_add' (integrable_const _) hY,
    integral_const,probReal_univ,one_smul] at hi
  rw [circle_eval hF hq]
  apply le_of_mul_le_mul_left _ hd
  exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm g) hd.le).trans
    (by linarith only [hi,hb])

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {H B γ : ℝ}

omit mΩ in
private lemma avg_measurable {m : MeasurableSpace Ω} {f : Ω → ℝ → ℝ}
    (hf : CompactObservable (m.prod inferInstance) (Function.uncurry f)) :
    Measurable[m] (fun ω => ∫ θ, f ω θ ∂angle) := by
  let _ : MeasurableSpace Ω := m
  exact (StronglyMeasurable.integral_prod_right (f := f) (ν := angle)
    hf.measurable.stronglyMeasurable).measurable

/-- Conditional energy inequalities at fixed spectral parameters
imply simultaneous estimates at all vertices and all parameters of
the smaller disk. -/
theorem ae_disk (ℱ : Filtration ℝ mΩ)
    (F : ℕ → ℕ → Ω → ℂ → E) (Y : ℕ → ℕ → Ω → ℝ → ℝ)
    (hF : ∀ m i ω, Hol 15 (F m i ω))
    (hY : ∀ m i, CompactObservable ((ℱ (node m i)).prod inferInstance)
      (Function.uncurry (Y m i)))
    (hH : 0 ≤ H) (hi : ∀ m ω θ, Y m 0 ω θ = B*step m)
    (hn : ∀ m i ω θ, ‖F m i ω (point θ)‖^2 ≤ Y m i ω θ)
    (h : ∀ m i, ∀ A : Set Ω, MeasurableSet[ℱ (node m i)] A → ∀ θ,
      (∫ ω in A, Y m (i+1) ω θ ∂μ) ≤
        (1+H*step m) * (∫ ω in A, Y m i ω θ ∂μ))
    (hγ : γ < 1/2) (N : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ i ≤ N*2^m, ∀ q : ℂ, ‖q-1‖ ≤ 10 →
      ‖F m i ω q‖ ≤ 6*step m^γ := by
  let V := fun m i ω => ∫ θ, Y m i ω θ ∂angle
  have hm : ∀ m i, Measurable[ℱ (node m i)] (V m i) :=
    fun m i => avg_measurable (hY m i)
  have hb : ∀ m i, CompactObservable (inferInstance : MeasurableSpace (Ω × ℝ))
      (Function.uncurry (Y m i)) :=
    fun m i => (hY m i).mono (MeasurableSpace.prod_mono (ℱ.le _) le_rfl)
  have hv : ∀ m i, Integrable (V m i) μ :=
    fun m i => ((hb m i).integrable (μ.prod angle)).integral_prod_left
  have h₀ : ∀ m, (∫ ω, V m 0 ω ∂μ) ≤ B*step m := by
    intro m
    simp [V,hi]
  have hp : ∀ m i ω, 0 ≤ V m i ω := fun m i ω =>
    integral_nonneg fun θ => (sq_nonneg _).trans (hn _ _ _ _)
  have he : ∀ m i, ∀ A : Set Ω, MeasurableSet[ℱ (node m i)] A →
      (∫ ω in A, V m (i+1) ω ∂μ) ≤ (1+H*step m) * (∫ ω in A, V m i ω ∂μ) := by
    intro m i A hA
    have hx := fun j => (hb m j).integrable ((μ.restrict A).prod angle)
    unfold V
    rw [integral_integral_swap (f := Y m (i+1)) (hx _),
      integral_integral_swap (f := Y m i) (hx _),← integral_const_mul]
    exact integral_mono (hx _).integral_prod_right
      ((hx _).integral_prod_right.const_mul _) (h m i A hA)
  filter_upwards [ae_grid_energy ℱ hH hm hv hp h₀ he hγ N] with ω hω
  filter_upwards [hω] with m hₘ
  intro i hᵢ q hq
  have hz : Integrable (Y m i ω) angle :=
    ((hb m i).precomp (measurable_prodMk_left (x := ω))).integrable angle
  exact circle_bound (hF m i ω) hq hz (hn m i ω)
    (Real.rpow_pos_of_pos (step_pos m) _) (hₘ i hᵢ).le

end Dyadic
end Kpz.Profile.Sphere

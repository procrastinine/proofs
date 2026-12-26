import Kpz.ThermalPressure.JointList
import Kpz.ThermalPressure.JointCyclic

/-!
# The spectral law of a single site

The charge of a cell is the sum of the charges of its sites. If a row is the
translation by one site, the difference of the cell charge and its translate
by one site equals the difference of the charge of one site and its
translate by a cell. The spectral law of a site is therefore the law of the
cell multiplied by the quotient of the two dispersions.
-/

noncomputable section

open MeasureTheory Filter Kpz.ThermalTransport Kpz.Profile.Cut Kpz.Profile
open scoped Topology ComplexConjugate InnerProductSpace

namespace Kpz.ThermalPressure.Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e e' : H}
  [MeasurableSpace X] [BorelSpace X]

/-- The spectral law of a vector obtained by applying a function of the spectrum. -/
lemma law_multiplier (f g : C(X,ℂ)) (e : H) :
    ⟪ρ g e,ρ f (ρ g e)⟫_ℂ = ∫ x, f x*((‖g x‖^2:ℝ):ℂ) ∂cyclicLaw ρ e := by
  have h := integral_cyclicLaw ρ e (star g*(f*g))
  rw [map_mul,map_star,map_mul,ContinuousLinearMap.star_eq_adjoint] at h
  change _ = ⟪e,ContinuousLinearMap.adjoint (ρ g) (ρ f (ρ g e))⟫_ℂ at h
  rw [ContinuousLinearMap.adjoint_inner_right] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change conj (g x)*(f x*g x) = _
  simp only
  rw [Complex.ofReal_pow,← Complex.mul_conj']
  ring

/-- **The law of a site from the law of a cell.** -/
theorem site_law (A : Model E R ρ) (j : ι) (hrel : e - R j e = e' - E.T (-1) e')
    (h₁ : ∀ᵐ x ∂cyclicLaw ρ e, A.delta x ≠ 0) (h₂ : ∀ᵐ x ∂cyclicLaw ρ e', A.delta x ≠ 0)
    (hi : Integrable (fun x => ‖1 - A.row j x‖^2/‖A.delta x‖^2) (cyclicLaw ρ e))
    (P : C(X,ℂ)) (hP : ∀ x, ‖P x‖ ≤ 1) :
    ∫ x, P x*((‖1 - A.row j x‖^2/‖A.delta x‖^2:ℝ):ℂ) ∂cyclicLaw ρ e = ⟪e',ρ P e'⟫_ℂ := by
  have hfin (a : H) : IsFiniteMeasure (cyclicLaw ρ a) := by unfold cyclicLaw; infer_instance
  let := hfin e
  let := hfin e'
  obtain ⟨g,hg⟩ : ∃ g : C(X,ℂ), g = 1 - A.row j := ⟨_,rfl⟩
  obtain ⟨u,hu⟩ : ∃ u : C(X,ℂ), u = 1 - A.space (-1) := ⟨_,rfl⟩
  have hgx (x) : g x = 1 - A.row j x := by rw [hg]; rfl
  have hux (x) : u x = A.delta x := by rw [hu]; rfl
  have hvec : ρ g e = ρ u e' := by
    rw [hg,hu,map_sub,map_sub,map_one,A.action,A.shift]
    exact hrel
  obtain ⟨c,hc⟩ : ∃ c : ℕ → C(X,ℂ), c = fun n =>
      ⟨fun x => ((1/(‖u x‖^2+1/((n:ℝ)+1)):ℝ):ℂ),by
        have h₀ : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
        have h₁ : Continuous fun x => ‖u x‖^2+1/((n:ℝ)+1) :=
          (u.continuous.norm.pow 2).add continuous_const
        have h₂ (x) : ‖u x‖^2+1/((n:ℝ)+1) ≠ 0 := by
          have := sq_nonneg ‖u x‖
          linarith
        exact Complex.continuous_ofReal.comp (continuous_const.div h₁ h₂)⟩ := ⟨_,rfl⟩
  have hcx (n x) : c n x = ((1/(‖u x‖^2+1/((n:ℝ)+1)):ℝ):ℂ) := by rw [hc]; rfl
  have heq (n : ℕ) : ∫ x, (P*c n) x*((‖g x‖^2:ℝ):ℂ) ∂cyclicLaw ρ e =
      ∫ x, (P*c n) x*((‖u x‖^2:ℝ):ℂ) ∂cyclicLaw ρ e' := by
    rw [← law_multiplier,← law_multiplier,hvec]
  have hzero : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim (x) (hx : A.delta x ≠ 0) (a : ℝ) :
      Tendsto (fun n => (P*c n) x*((a:ℝ):ℂ)) atTop (𝓝 (P x*((a/‖A.delta x‖^2:ℝ):ℂ))) := by
    have hx' : 0 < ‖A.delta x‖^2 := by positivity
    have h₃ : Tendsto (fun n : ℕ => 1/(‖u x‖^2+1/((n:ℝ)+1))) atTop (𝓝 (1/‖A.delta x‖^2)) := by
      have := (tendsto_const_nhds (x := (1:ℝ))).div (hzero.const_add (‖u x‖^2))
        (by rw [add_zero,hux]; exact hx'.ne')
      rw [add_zero,hux] at this
      rw [hux]
      exact this
    have h₄ := (((Complex.continuous_ofReal.tendsto _).comp h₃).const_mul (P x)).mul_const (a:ℂ)
    refine (h₄.congr fun n => ?_).trans (le_of_eq ?_)
    · simp only [Function.comp,ContinuousMap.mul_apply,hcx]
    · congr 1; push_cast; ring
  have hbound (n : ℕ) (x) (a : ℝ) (ha : 0 ≤ a) (hx : A.delta x ≠ 0) :
      ‖(P*c n) x*((a:ℝ):ℂ)‖ ≤ a/‖A.delta x‖^2 := by
    have hx' : 0 < ‖A.delta x‖^2 := by positivity
    rw [ContinuousMap.mul_apply,hcx,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg ha,Real.norm_of_nonneg (by positivity),hux]
    have h₃ : 1/(‖A.delta x‖^2+1/((n:ℝ)+1)) ≤ 1/‖A.delta x‖^2 :=
      one_div_le_one_div_of_le hx' (le_add_of_nonneg_right (by positivity))
    calc _ ≤ 1*(1/‖A.delta x‖^2)*a := by gcongr; exact hP x
      _ = _ := by ring
  have hmeas (n : ℕ) (b : C(X,ℂ)) (μ : Measure X) : AEStronglyMeasurable
      (fun x => (P*c n) x*((‖b x‖^2:ℝ):ℂ)) μ :=
    (by fun_prop : Continuous fun x => (P*c n) x*((‖b x‖^2:ℝ):ℂ)).measurable.aestronglyMeasurable
  have l₁ := tendsto_integral_of_dominated_convergence
    (fun x => ‖1 - A.row j x‖^2/‖A.delta x‖^2) (fun n => hmeas n g (cyclicLaw ρ e)) hi
    (fun n => h₁.mono fun x hx => by
      have := hbound n x (‖g x‖^2) (by positivity) hx
      rwa [hgx] at this ⊢)
    (h₁.mono fun x hx => hlim x hx (‖g x‖^2))
  have l₂ := tendsto_integral_of_dominated_convergence
    (fun _ => (1:ℝ)) (fun n => hmeas n u (cyclicLaw ρ e')) (integrable_const 1)
    (fun n => h₂.mono fun x hx => by
      have := hbound n x (‖u x‖^2) (by positivity) hx
      rw [hux] at this ⊢
      rwa [div_self (by positivity)] at this)
    (h₂.mono fun x hx => hlim x hx (‖u x‖^2))
  have h₃ := tendsto_nhds_unique (l₁.congr heq) l₂
  simp only [hgx] at h₃
  rw [h₃,← integral_cyclicLaw]
  refine integral_congr_ae (h₂.mono fun x hx => ?_)
  simp only [hux]
  rw [div_self (by positivity)]
  simp

/-- The zero momentum has no spectral weight in the law of any core vector. -/
theorem Model.momentum_null_core (A : Model E R ρ) (hc : e ∈ E.core) :
    ∀ᵐ x ∂cyclicLaw ρ e, A.delta x ≠ 0 := by
  have hfin (a : H) : IsFiniteMeasure (cyclicLaw ρ a) := by unfold cyclicLaw; infer_instance
  let := hfin e
  by_cases h₀ : e = 0
  · have h := integral_cyclicLaw ρ e 1
    have h₁ : (cyclicLaw ρ e).real Set.univ = 0 := by
      rw [h₀] at h ⊢
      simpa using congrArg Complex.re h
    have h₂ : cyclicLaw ρ e = 0 :=
      Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h₁)
    rw [h₂]
    simp
  have hr : 0 < ‖e‖ := norm_pos_iff.mpr h₀
  obtain ⟨a,ha⟩ : ∃ a : H, a = ((‖e‖⁻¹:ℝ):ℂ) • e := ⟨_,rfl⟩
  have hae : e = ((‖e‖:ℝ):ℂ) • a := by
    rw [ha,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hr.ne',Complex.ofReal_one,one_smul]
  have ha₁ : ‖a‖ = 1 := by
    rw [ha,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hr.ne']
  let := hfin a
  obtain ⟨D⟩ := transform_exists ρ ha₁
  have hnull := A.momentum_null D ha₁ (by rw [ha]; exact E.core.smul_mem _ hc)
  obtain ⟨u,hu⟩ : ∃ u : C(X,ℂ), u = 1 - A.space (-1) := ⟨_,rfl⟩
  have hux (x) : u x = A.delta x := by rw [hu]; rfl
  obtain ⟨f,hf⟩ : ∃ f : ℕ → C(X,ℂ), f = fun n =>
      ⟨fun x => ((1/(1+(n:ℝ)*‖u x‖^2):ℝ):ℂ),by
        have h₁ : Continuous fun x => 1+(n:ℝ)*‖u x‖^2 :=
          continuous_const.add (continuous_const.mul (u.continuous.norm.pow 2))
        have h₂ (x) : 1+(n:ℝ)*‖u x‖^2 ≠ 0 := by
          have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ‖u x‖)
          linarith
        exact Complex.continuous_ofReal.comp (continuous_const.div h₁ h₂)⟩ :=
    ⟨_,rfl⟩
  have hfx (n x) : f n x = ((1/(1+(n:ℝ)*‖A.delta x‖^2):ℝ):ℂ) := by rw [hf,← hux]; rfl
  have hscale (n : ℕ) : ∫ x, 1/(1+(n:ℝ)*‖A.delta x‖^2) ∂cyclicLaw ρ e =
      ‖e‖^2*∫ x, 1/(1+(n:ℝ)*‖A.delta x‖^2) ∂cyclicLaw ρ a := by
    have h₁ := integral_cyclicLaw ρ e (f n)
    have h₂ := integral_cyclicLaw ρ a (f n)
    simp only [hfx] at h₁ h₂
    rw [integral_complex_ofReal] at h₁ h₂
    have h₃ : ⟪e,ρ (f n) e⟫_ℂ = ((‖e‖^2:ℝ):ℂ)*⟪a,ρ (f n) a⟫_ℂ := by
      conv_lhs => rw [hae]
      rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
      push_cast; ring
    rw [h₃,← h₂,← Complex.ofReal_mul] at h₁
    exact Complex.ofReal_injective h₁
  have hlim : Tendsto (fun n : ℕ => ∫ x, 1/(1+(n:ℝ)*‖A.delta x‖^2) ∂cyclicLaw ρ a) atTop
      (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := cyclicLaw ρ a) (f := fun _ => (0:ℝ))
      (F := fun (n : ℕ) x => 1/(1+(n:ℝ)*‖A.delta x‖^2)) (fun _ => (1:ℝ))
      (fun n => (measurable_const.div (measurable_const.add
        (measurable_const.mul (A.delta_measurable.norm.pow_const 2)))).aestronglyMeasurable)
      (integrable_const 1) (fun n => ae_of_all _ fun x => ?_) (hnull.mono fun x hx => ?_)
    · simpa using this
    · rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)
    · have h₁ : 0 < ‖A.delta x‖^2 := by positivity
      exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
        (tendsto_natCast_atTop_atTop.atTop_mul_const h₁))
  obtain ⟨s,hs⟩ : ∃ s : Set X, s = {x | A.delta x = 0} := ⟨_,rfl⟩
  have hm : MeasurableSet s := by
    rw [hs]; exact A.delta_measurable (measurableSet_singleton 0)
  have hle (n : ℕ) : (cyclicLaw ρ e).real s ≤
      ‖e‖^2*∫ x, 1/(1+(n:ℝ)*‖A.delta x‖^2) ∂cyclicLaw ρ a := by
    rw [← hscale,← integral_indicator_one hm]
    have hi : Integrable (fun x => 1/(1+(n:ℝ)*‖A.delta x‖^2)) (cyclicLaw ρ e) :=
      (integrable_const (1:ℝ)).mono' (measurable_const.div (measurable_const.add
        (measurable_const.mul (A.delta_measurable.norm.pow_const 2)))).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity))
    refine integral_mono_of_nonneg (ae_of_all _ fun x => Set.indicator_nonneg (by simp) x) hi
      (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      rw [hs] at hx
      simp only [Set.mem_setOf_eq] at hx
      simp [hx]
    · rw [Set.indicator_of_notMem hx]
      positivity
  have h₁ : (cyclicLaw ρ e).real s ≤ 0 := by
    have := ge_of_tendsto' (hlim.const_mul (‖e‖^2)) hle
    rwa [mul_zero] at this
  have h₂ : cyclicLaw ρ e s = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm h₁ measureReal_nonneg)
  rw [hs] at h₂
  exact ae_iff.mpr (by simpa using h₂)

end Kpz.ThermalPressure.Joint

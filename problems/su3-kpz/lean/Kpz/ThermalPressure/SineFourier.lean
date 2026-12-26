import Kpz.ThermalPressure.VarianceFourier
import Kpz.ThermalTransport.SineTransform

/-!
# The odd part of the current spectrum as a Fourier series

The doubling defect of the asymmetry at a fixed momentum is an odd function of the momentum, up to
the symmetrization of the spectrum. Its sine coefficients are integrals over the joint spectral law
of the momentum and the frequency, with the weight `(sin tω - 2 sin (tω/2))/|δ|²`. This weight is
integrable because it is at most twice the weight `(1 - cos (tω/2))/|δ|²` of the variance. As for
the variance, the coefficients of a cell are those of a site at the multiples of the cell length.
-/

noncomputable section

open Real MeasureTheory Filter Finset Kpz.ThermalTransport Kpz.Profile.Cut Kpz.Profile
open scoped Topology ComplexConjugate InnerProductSpace

namespace Kpz.ThermalTransport
open ThermalPressure.Pulse

lemma sin_orthogonal (x y : ℤ) : ∫ p, sin (x*p)*sin (y*p) ∂circleMeasure =
    π*((if x = y then 1 else 0) - if x = -y then 1 else 0) := by
  have h (n : ℤ) : ∫ p, cos (n*p) ∂circleMeasure = if n = 0 then 2*π else 0 := by
    have h₁ := cos_orthogonal n 0
    simp only [Int.cast_zero,zero_mul,cos_zero,mul_one,neg_zero] at h₁
    rw [h₁]
    split_ifs <;> ring
  have hi (n : ℤ) : Integrable (fun p : ℝ => cos (n*p)) circleMeasure :=
    (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun p => abs_cos_le_one _)
  have h₁ : ∫ p, sin (x*p)*sin (y*p) ∂circleMeasure =
      ((∫ p, cos ((x-y:ℤ)*p) ∂circleMeasure) - ∫ p, cos ((x+y:ℤ)*p) ∂circleMeasure)/2 := by
    rw [← integral_sub (hi _) (hi _),← integral_div]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    push_cast
    rw [sub_mul,add_mul,cos_sub,cos_add]; ring
  rw [h₁,h,h]
  simp only [sub_eq_zero,← eq_neg_iff_add_eq_zero]
  split_ifs <;> ring

/-- The sine coefficients of a sine series. -/
lemma sine_series {c : ℤ → ℝ} (hc : Summable c) (x : ℤ) :
    ∫ p, sin (x*p)*(∑' y : ℤ, sin (p*y)*c y) ∂circleMeasure = π*(c x - c (-x)) := by
  obtain ⟨F,hF⟩ : ∃ F : ℤ → ℝ → ℝ, F = fun (y : ℤ) (p : ℝ) => sin (x*p)*(sin (y*p)*c y) :=
    ⟨_,rfl⟩
  have hb (y : ℤ) (p : ℝ) : ‖F y p‖ ≤ |c y| := by
    rw [hF]
    simp only
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (abs_sin_le_one _)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _))
  have hi (y : ℤ) : Integrable (F y) circleMeasure :=
    (integrable_const |c y|).mono' (by rw [hF]; fun_prop) (ae_of_all _ (hb y))
  have hn (y : ℤ) : ∫ p, ‖F y p‖ ∂circleMeasure ≤ 2*π*|c y| := by
    have h₁ : ∫ _ : ℝ, |c y| ∂circleMeasure = 2*π*|c y| := by
      rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le
        (by linarith [pi_pos])]
      ring
    rw [← h₁]
    exact integral_mono (hi y).norm (integrable_const _) (hb y)
  have h₁ := integral_tsum_of_summable_integral_norm hi
    (Summable.of_nonneg_of_le (fun y => integral_nonneg fun _ => norm_nonneg _) hn
      (hc.abs.mul_left _))
  have h₂ (y : ℤ) : ∫ p, F y p ∂circleMeasure =
      π*c y*((if x = y then 1 else 0) - if x = -y then 1 else 0) := by
    rw [hF]
    simp only [← mul_assoc]
    rw [integral_mul_const,sin_orthogonal]; ring
  have h₃ : ∑' y, ∫ p, F y p ∂circleMeasure = π*(c x - c (-x)) := by
    simp only [h₂,mul_sub]
    rw [Summable.tsum_sub,tsum_eq_single x,tsum_eq_single (-x)]
    · simp
    · intro y hy
      rw [ite_eq_right (fun h => hy (by rw [h,neg_neg])),mul_zero]
    · intro y hy
      rw [ite_eq_right (fun h => hy h.symm),mul_zero]
    · exact summable_of_ne_finset_zero (s := {x}) fun y hy => by
        rw [ite_eq_right (fun h => hy (by simp [h])),mul_zero]
    · exact summable_of_ne_finset_zero (s := {-x}) fun y hy => by
        rw [ite_eq_right (fun h => hy (by simp [h])),mul_zero]
  rw [h₃] at h₁
  rw [h₁]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [hF]
  rw [tsum_mul_left]
  simp only [mul_comm p]

namespace Correlation
variable (Y : Correlation) {Z : Spectrum} (hs : Y.HasSine Z.S)
include hs

/-- The sine coefficients of the second difference of the doubling defect. -/
theorem doubling_coefficient (t : ℝ) (x : ℤ) :
    ∫ p, sin (x*p)*((2-2*cos p)*Z.doubling p t) ∂circleMeasure =
      -(2*π/Y.χ*((Y.C t x - 2*Y.C (t/2) x) - (Y.C t (-x) - 2*Y.C (t/2) (-x)))) := by
  have hc (t : ℝ) : Summable (Y.C t) := (Y.summable_abs t).of_abs
  have h₁ := sine_series ((hc t).sub ((hc (t/2)).mul_left 2)) x
  have h₂ : ∫ p, sin (x*p)*((2-2*cos p)*Z.doubling p t) ∂circleMeasure =
      -2/Y.χ*∫ p, sin (x*p)*(∑' y : ℤ, sin (p*y)*(Y.C t y - 2*Y.C (t/2) y)) ∂circleMeasure := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    have h₃ := Z.doubling_sine p t
    rw [hs,hs,Fibre.Dk_sq] at h₃
    have h₄ : ∑' y : ℤ, sin (p*y)*(Y.C t y - 2*Y.C (t/2) y) =
        (∑' y : ℤ, sin (p*y)*Y.C t y) - 2*∑' y : ℤ, sin (p*y)*Y.C (t/2) y := by
      rw [← tsum_mul_left,← (Y.summable_sin p t).tsum_sub ((Y.summable_sin p (t/2)).mul_left 2)]
      exact tsum_congr fun y => by ring
    rw [h₄]
    linear_combination 2*sin (x*p)*h₃
  rw [h₂,h₁]
  ring

/-- **The doubling defect and a spectral law.** A joint law of a momentum and a frequency that
represents the two-point function determines the sine coefficients of the doubling defect. -/
theorem doubling_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {θ ω δ : Ω → ℝ} {t : ℝ}
    (hZ : Continuous fun p => Z.doubling p t) (hθ : Measurable θ) (hω : Measurable ω)
    (hδ : Measurable δ) (hδ₀ : ∀ w, 0 ≤ δ w)
    (hi : Integrable (fun w => (1-cos (t/2*ω w))/δ w) μ)
    (hlaw : ∀ (s : ℝ) (x : ℤ),
      Integrable (fun w => sin (x*θ w)*((2-2*cos (θ w))*(sin (s*ω w)/δ w))) μ ∧
        ∫ w, sin (x*θ w)*((2-2*cos (θ w))*(sin (s*ω w)/δ w)) ∂μ = -(Y.C s x - Y.C s (-x))/2)
    (x : ℤ) : ∫ w, sin (x*θ w)*((sin (t*ω w) - 2*sin (t/2*ω w))/δ w) ∂μ =
      Y.χ/(4*π)*∫ p, sin (x*p)*Z.doubling p t ∂circleMeasure := by
  have hf : Integrable (fun w => (sin (t*ω w) - 2*sin (t/2*ω w))/δ w) μ := by
    refine (hi.const_mul 2).mono' (((measurable_sin.comp (hω.const_mul t)).sub
      ((measurable_sin.comp (hω.const_mul (t/2))).const_mul 2)).div hδ).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    have h₁ : sin (t*ω w) - 2*sin (t/2*ω w) = -(2*sin (t/2*ω w)*(1 - cos (t/2*ω w))) := by
      rw [show t*ω w = 2*(t/2*ω w) by ring,sin_two_mul]; ring
    have h₂ : 0 ≤ 1 - cos (t/2*ω w) := by linarith [cos_le_one (t/2*ω w)]
    rw [norm_div,Real.norm_of_nonneg (hδ₀ w),← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (hδ₀ w)
    rw [h₁,norm_neg,norm_mul,norm_mul,Real.norm_of_nonneg h₂,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_two]
    have h₃ := mul_le_mul_of_nonneg_right (abs_sin_le_one (t/2*ω w)) h₂
    linarith
  have hg : Integrable (fun p => Y.χ/(4*π)*Z.doubling p t) circleMeasure :=
    ((hZ.integrableOn_Icc (a := -π) (b := π)).mono_set Set.Ioc_subset_Icc_self).const_mul _
  refine (sine_unique (φ := fun p => p) hθ measurable_id hf hg (fun x => ?_) x).trans ?_
  · obtain ⟨i₁,e₁⟩ := hlaw t x
    obtain ⟨i₂,e₂⟩ := hlaw (t/2) x
    have h₁ : ∫ w, sin (x*θ w)*((2-2*cos (θ w))*((sin (t*ω w) - 2*sin (t/2*ω w))/δ w)) ∂μ =
        -(Y.C t x - Y.C t (-x))/2 - 2*(-(Y.C (t/2) x - Y.C (t/2) (-x))/2) := by
      rw [← e₁,← e₂,← integral_const_mul]
      refine Eq.trans ?_ (integral_sub i₁ (i₂.const_mul 2))
      exact integral_congr_ae (ae_of_all _ fun w => by simp only; ring)
    have h₂ : ∫ p, sin (x*p)*((2-2*cos p)*(Y.χ/(4*π)*Z.doubling p t)) ∂circleMeasure =
        Y.χ/(4*π)*∫ p, sin (x*p)*((2-2*cos p)*Z.doubling p t) ∂circleMeasure := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun p => by simp only; ring)
    have hχ := Y.χ_pos.ne'
    rw [h₁,h₂,Y.doubling_coefficient hs]
    field_simp
    ring
  · rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p => by simp only; ring)

end Correlation
end Kpz.ThermalTransport

namespace Kpz.ThermalPressure.Joint
open Pulse

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H} [MeasurableSpace X] [BorelSpace X]
  {j : ι} {m : ℕ} {f : ℤ → H}

namespace Sites

/-- The product of two sines in terms of the phase. -/
lemma phase_sine {δ : X → ℂ} {k ω : X → ℝ}
    (hi : ∀ (t : ℝ) (x : ℤ), Integrable (fun w => (1 - Real.cos (t*ω w + x*k w))/‖δ w‖^2)
      (cyclicLaw ρ e)) (t : ℝ) (x : ℤ) :
    Integrable (fun w => sin (x*k w)*(sin (t*ω w)/‖δ w‖^2)) (cyclicLaw ρ e) ∧
    ∫ w, sin (x*k w)*(sin (t*ω w)/‖δ w‖^2) ∂cyclicLaw ρ e =
      (phase ρ e δ k ω t x - phase ρ e δ k ω t (-x))/2 := by
  have h₁ (w : X) : ((1 - Real.cos (t*ω w + x*k w))/‖δ w‖^2 -
      (1 - Real.cos (t*ω w + (-x:ℤ)*k w))/‖δ w‖^2)/2 = sin (x*k w)*(sin (t*ω w)/‖δ w‖^2) := by
    push_cast
    rw [neg_mul,← sub_eq_add_neg,cos_add,cos_sub]; ring
  refine ⟨(((hi t x).sub (hi t (-x))).div_const 2).congr (ae_of_all _ h₁),?_⟩
  unfold phase
  rw [← integral_sub (hi _ _) (hi _ _),← integral_div]
  exact integral_congr_ae (ae_of_all _ fun w => (h₁ w).symm)

variable (h : Sites E R j m f) (A : Model E R ρ) (he : e = ∑ a : Fin m, f (a.val:ℤ))
  {k ω : X → ℝ} (hk : ∀ w, k w = -A.rowArg j w)
  (hω : ∀ t : ℝ, ∀ᵐ x ∂cyclicLaw ρ e, Complex.exp ((t:ℂ) * ω x * Complex.I) = A.time t x)
  (hi : ∀ (t : ℝ) (x : ℤ), Integrable (fun w => (1 - Real.cos (t*ω w + x*k w))/‖A.delta w‖^2)
    (cyclicLaw ρ e))
include h he hk

lemma cell_sin (x : ℤ) : ∀ᵐ w ∂cyclicLaw ρ e,
    sin (x*-Complex.arg (A.space (-1) w)) = sin ((x*m:ℤ)*k w) := by
  filter_upwards [h.cell_phase A he] with w hw
  have h₁ : Complex.exp ((Complex.arg (A.space (-1) w):ℝ)*Complex.I) = A.space (-1) w := by
    have h₂ := Complex.norm_mul_exp_arg_mul_I (A.space (-1) w)
    rwa [A.space_unit,Complex.ofReal_one,one_mul] at h₂
  have h₂ := congrArg (fun z : ℂ => (z^(-x)).im) (h₁.trans hw)
  simp only [← Complex.exp_int_mul] at h₂
  rw [show ((-x:ℤ):ℂ)*((Complex.arg (A.space (-1) w):ℝ)*Complex.I) =
      ((x*-Complex.arg (A.space (-1) w):ℝ):ℂ)*Complex.I by push_cast; ring,
    show ((-x:ℤ):ℂ)*((m*A.rowArg j w:ℝ)*Complex.I) = (((x*m:ℤ)*k w:ℝ):ℂ)*Complex.I by
      rw [hk]; push_cast; ring,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im] at h₂
  exact h₂

include hω hi

/-- **The doubling defect at a site as a Fourier series.** -/
theorem sine_coefficients (hωm : Measurable ω) {Y : Correlation} {Z : Spectrum}
    (hs : Y.HasSine Z.S) (hY : ∀ t x, Y.C t x = (⟪f 0,E.U t (f x)⟫_ℂ).re) {t : ℝ}
    (hZ : Continuous fun p => Z.doubling p t) (x : ℤ) :
    ∫ w, sin (x*k w)*((sin (t*ω w) - 2*sin (t/2*ω w))/‖A.delta w‖^2) ∂cyclicLaw ρ e =
      Y.χ/(4*π)*∫ p, sin (x*p)*Z.doubling p t ∂circleMeasure := by
  have hkm : Measurable k := by
    rw [show k = fun w => -A.rowArg j w from funext hk]
    exact (A.rowArg_measurable j).neg
  refine Y.doubling_law hs hZ hkm hωm
    (δ := fun w => ‖A.delta w‖^2) (A.delta_measurable.norm.pow_const 2) (fun w => sq_nonneg _)
    ((hi (t/2) 0).congr (ae_of_all _ fun w => by simp)) (fun s x => ?_) x
  obtain ⟨i₀,e₀⟩ := phase_sine hi s x
  obtain ⟨i₁,e₁⟩ := phase_sine hi s (x+1)
  obtain ⟨i₂,e₂⟩ := phase_sine hi s (x-1)
  have h₁ (w : X) : 2*(sin (x*k w)*(sin (s*ω w)/‖A.delta w‖^2)) -
      (sin ((x+1:ℤ)*k w)*(sin (s*ω w)/‖A.delta w‖^2) +
        sin ((x-1:ℤ)*k w)*(sin (s*ω w)/‖A.delta w‖^2)) =
      sin (x*k w)*((2-2*cos (k w))*(sin (s*ω w)/‖A.delta w‖^2)) := by
    push_cast
    rw [show ((x:ℝ)+1)*k w = x*k w+k w by ring,show ((x:ℝ)-1)*k w = x*k w-k w by ring,
      sin_add,sin_sub]
    ring
  refine ⟨((i₀.const_mul 2).sub (i₁.add i₂)).congr (ae_of_all _ h₁),?_⟩
  refine (integral_congr_ae (ae_of_all _ fun w => (h₁ w).symm)).trans
    ((integral_sub (i₀.const_mul 2) (i₁.add i₂)).trans ?_)
  have h₂ := h.difference A he hk hω hi s x
  have h₃ := h.difference A he hk hω hi s (-x)
  rw [← hY] at h₂ h₃
  rw [show -x+1 = -(x-1) by ring,show -x-1 = -(x+1) by ring] at h₃
  rw [integral_const_mul,integral_add' i₁ i₂,e₀,e₁,e₂]
  linarith

end Sites

/-- **The doubling defect at a cell as a Fourier series.** -/
theorem Model.sine_coefficients (A : Model E R ρ) {ω : X → ℝ} (hωm : Measurable ω)
    (hω : ∀ t : ℝ, ∀ᵐ x ∂cyclicLaw ρ e, Complex.exp ((t:ℂ) * ω x * Complex.I) = A.time t x)
    (he : e ∈ E.core) {Y : Correlation} {Z : Spectrum} (hs : Y.HasSine Z.S)
    (hY : ∀ t x, Y.C t x = (⟪e,E.T x (E.U t e)⟫_ℂ).re) {t : ℝ}
    (hZ : Continuous fun p => Z.doubling p t)
    (hint : Integrable (fun w => (1-cos (t/2*ω w))/‖A.delta w‖^2) (cyclicLaw ρ e)) (x : ℤ) :
    ∫ w, sin (x*-Complex.arg (A.space (-1) w))*
      ((sin (t*ω w) - 2*sin (t/2*ω w))/‖A.delta w‖^2) ∂cyclicLaw ρ e =
      Y.χ/(4*π)*∫ p, sin (x*p)*Z.doubling p t ∂circleMeasure := by
  have hfin : IsFiniteMeasure (cyclicLaw ρ e) := by unfold cyclicLaw; infer_instance
  obtain ⟨θ,hθ⟩ : ∃ θ : X → ℝ, θ = fun w => -Complex.arg (A.space (-1) w) := ⟨_,rfl⟩
  have hθm : Measurable θ := by
    rw [hθ]; exact (Complex.measurable_arg.comp (A.space (-1)).continuous.measurable).neg
  have hdelta (w) : ‖A.delta w‖^2 = 2-2*cos (θ w) := by rw [hθ,cos_neg]; exact A.delta_sq w
  have hlaw (s : ℝ) (x : ℤ) : ∫ w, cos (s*ω w + x*θ w) ∂cyclicLaw ρ e = Y.C s x := by
    rw [← A.two_point hω hY s x,hθ]
    exact integral_congr_ae (ae_of_all _ fun w => by simp only; congr 1; ring)
  have hci (s : ℝ) (x : ℤ) : Integrable (fun w => cos (s*ω w + x*θ w)) (cyclicLaw ρ e) :=
    (integrable_const (1:ℝ)).mono' (measurable_cos.comp ((hωm.const_mul s).add
      (hθm.const_mul _))).aestronglyMeasurable (ae_of_all _ fun w => abs_cos_le_one _)
  have key := Y.doubling_law hs hZ hθm hωm (μ := cyclicLaw ρ e)
    (δ := fun w => ‖A.delta w‖^2) (A.delta_measurable.norm.pow_const 2) (fun w => sq_nonneg _)
    hint (fun s x => by
      have h₁ : ∀ᵐ w ∂cyclicLaw ρ e, -(cos (s*ω w + x*θ w) - cos (s*ω w + (-x:ℤ)*θ w))/2 =
          sin (x*θ w)*((2-2*cos (θ w))*(sin (s*ω w)/‖A.delta w‖^2)) := by
        filter_upwards [A.momentum_null_core he] with w hw
        have h₂ : ‖A.delta w‖^2 ≠ 0 := by positivity
        rw [← hdelta,mul_div_cancel₀ _ h₂]
        push_cast
        rw [neg_mul,← sub_eq_add_neg,cos_sub,cos_add]; ring
      refine ⟨(((hci s x).sub (hci s (-x))).neg.div_const 2).congr h₁,?_⟩
      rw [← hlaw,← hlaw,← integral_sub (hci _ _) (hci _ _),← integral_neg,← integral_div]
      exact integral_congr_ae (h₁.mono fun w hw => hw.symm)) x
  rw [hθ] at key
  exact key

end Kpz.ThermalPressure.Joint

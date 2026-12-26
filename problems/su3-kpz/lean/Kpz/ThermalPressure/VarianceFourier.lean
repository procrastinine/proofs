import Kpz.ThermalPressure.CosineMean
import Kpz.ThermalPressure.SitePhase
import Kpz.ThermalPressure.VarianceBound

/-!
# The variance of the integrated current as a Fourier series

At a fixed momentum the variance of the integrated current is the change
of the spin spectrum divided by the square of the dispersion. Its Fourier
coefficients are integrals over the joint spectral law of the momentum and
the frequency: at a site the momentum is the phase of the translation by
one site, and at a cell it is the phase of the translation by a cell. The
two families of coefficients agree at the multiples of the cell length.
-/

noncomputable section

open Real MeasureTheory Filter Finset Kpz.ThermalTransport Kpz.Profile.Cut Kpz.Profile
open scoped Topology ComplexConjugate InnerProductSpace

namespace Kpz.ThermalTransport

/-- The circle of momenta. -/
abbrev circleMeasure : Measure ℝ := volume.restrict (Set.Ioc (-π) π)

lemma cos_orthogonal (x y : ℤ) : ∫ p, cos (x*p)*cos (y*p) ∂circleMeasure =
    π*((if x = y then 1 else 0) + if x = -y then 1 else 0) := by
  have h (n : ℤ) : ∫ p, cos (n*p) ∂circleMeasure = if n = 0 then 2*π else 0 := by
    rw [circleMeasure,← intervalIntegral.integral_of_le (by linarith [pi_pos])]
    split_ifs with hn
    · subst hn
      simp only [Int.cast_zero,zero_mul,cos_zero,intervalIntegral.integral_const,smul_eq_mul,
        mul_one]
      ring
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    rw [intervalIntegral.integral_comp_mul_left _ hn',integral_cos,mul_neg,sin_neg,
      sin_int_mul_pi]
    simp
  have hi (n : ℤ) : Integrable (fun p : ℝ => cos (n*p)) circleMeasure :=
    (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun p => abs_cos_le_one _)
  have h₁ : ∫ p, cos (x*p)*cos (y*p) ∂circleMeasure =
      ((∫ p, cos ((x-y:ℤ)*p) ∂circleMeasure) + ∫ p, cos ((x+y:ℤ)*p) ∂circleMeasure)/2 := by
    rw [← integral_add (hi _) (hi _),← integral_div]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    push_cast
    rw [sub_mul,add_mul,cos_sub,cos_add]; ring
  rw [h₁,h,h]
  simp only [sub_eq_zero,← eq_neg_iff_add_eq_zero]
  split_ifs <;> ring

namespace Spectrum
variable (X : Spectrum)

/-- The variance of the integrated current is bounded uniformly in the momentum. -/
lemma variance_bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ t k, X.variance k t ≤ t^2*B := by
  obtain ⟨M,hM₀,hM⟩ := X.currentBound
  refine ⟨M,measureReal_nonneg.trans (hM 0),fun t k => ?_⟩
  have h₁ := integral_mono (X.fejer_integrable k t) (integrable_const (t^2))
    (fun ω => (le_abs_self _).trans (fejer_norm t ω))
  rw [integral_const,smul_eq_mul,mul_comm] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (hM k) (sq_nonneg t))

end Spectrum

namespace Correlation
variable (Y : Correlation) {X : Spectrum} (hf : Y.HasTransform X.S)
include hf

omit hf in
lemma variance_quotient {k : ℝ} (hk : Dk k ≠ 0) (t : ℝ) :
    X.variance k t = 2*X.departure k t/Dk k^2 := by
  rw [X.departure_variance]
  field_simp

lemma variance_measurable (t : ℝ) :
    AEMeasurable (fun k => X.variance k t) circleMeasure := by
  refine ⟨fun k => 2*X.departure k t/Dk k^2,
    ((Y.continuous_departure hf t).measurable.const_mul 2).div (Dk_continuous.measurable.pow_const 2),?_⟩
  have h₁ : ∀ᵐ k ∂circleMeasure, k ≠ 0 :=
    ae_restrict_of_ae (Measure.ae_ne volume 0)
  filter_upwards [h₁,ae_restrict_mem measurableSet_Ioc] with k hk hm
  refine variance_quotient ?_ t
  have h₂ := Kpz.Transport.Dk_ge_abs_jordan (k := k) (abs_le.mpr ⟨hm.1.le,hm.2⟩)
  have h₃ : 0 < 2/π*|k| := by have := abs_pos.mpr hk; positivity
  linarith

lemma variance_integrable (t : ℝ) :
    Integrable (fun k => X.variance k t) circleMeasure := by
  obtain ⟨B,_,hB⟩ := X.variance_bounded
  refine (integrable_const (t^2*B)).mono' (Y.variance_measurable hf t).aestronglyMeasurable
    (ae_of_all _ fun k => ?_)
  rw [Real.norm_of_nonneg (X.variance_nonneg k t)]
  exact hB t k

/-- The cosine coefficients of the change of the spin spectrum. -/
theorem variance_coefficient (t : ℝ) (x : ℤ) :
    ∫ p, cos (x*p)*((2-2*cos p)*X.variance p t) ∂circleMeasure =
      -(2*π*(Y.change t x + Y.change t (-x))) := by
  have hs := (Y.summable_change t)
  obtain ⟨F,hF⟩ : ∃ F : ℤ → ℝ → ℝ, F = fun (y : ℤ) (p : ℝ) => cos (x*p)*(cos (y*p)*Y.change t y) :=
    ⟨_,rfl⟩
  have hi (y : ℤ) : Integrable (F y) circleMeasure := by
    rw [hF]
    refine (integrable_const |Y.change t y|).mono' (by fun_prop) (ae_of_all _ fun p => ?_)
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (abs_cos_le_one _)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _))
  have hn (y : ℤ) : ∫ p, ‖F y p‖ ∂circleMeasure ≤ 2*π*|Y.change t y| := by
    have h₁ : ∫ _ : ℝ, |Y.change t y| ∂circleMeasure = 2*π*|Y.change t y| := by
      rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le
        (by linarith [pi_pos])]
      ring
    rw [← h₁]
    refine integral_mono (hi y).norm (integrable_const _) fun p => ?_
    rw [hF]
    simp only [norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (abs_cos_le_one _)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _))
  have h₁ := integral_tsum_of_summable_integral_norm hi
    (Summable.of_nonneg_of_le (fun y => integral_nonneg fun _ => norm_nonneg _) hn
      (hs.abs.mul_left _))
  have h₂ (y : ℤ) : ∫ p, F y p ∂circleMeasure =
      π*Y.change t y*((if x = y then 1 else 0) + if x = -y then 1 else 0) := by
    rw [hF]
    simp only [← mul_assoc]
    rw [integral_mul_const,cos_orthogonal]; ring
  have h₃ : ∑' y, ∫ p, F y p ∂circleMeasure = π*(Y.change t x + Y.change t (-x)) := by
    simp only [h₂,mul_add]
    rw [Summable.tsum_add,tsum_eq_single x,tsum_eq_single (-x)]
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
  have h₄ : ∫ p, cos (x*p)*((2-2*cos p)*X.variance p t) ∂circleMeasure =
      -2*∫ p, ∑' y, F y p ∂circleMeasure := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    have h₅ : (2-2*cos p)*X.variance p t = 2*X.departure p t := by
      rw [X.departure_variance,Fibre.Dk_sq]; ring
    rw [h₅,Y.departure_eq_neg_sum hf,hF]
    simp only
    rw [tsum_mul_left]
    simp only [mul_comm p]
    ring
  rw [h₄,← h₁]; ring

end Correlation
end Kpz.ThermalTransport

namespace Kpz.ThermalPressure.Joint
open Pulse

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H} [MeasurableSpace X] [BorelSpace X]
  {j : ι} {m : ℕ} {f : ℤ → H}

/-- A function of the spectrum that annihilates a vector vanishes almost everywhere for its
law. -/
lemma null_multiplier (g : C(X,ℂ)) (h : ρ g e = 0) : ∀ᵐ x ∂cyclicLaw ρ e, g x = 0 := by
  have hfin : IsFiniteMeasure (cyclicLaw ρ e) := by unfold cyclicLaw; infer_instance
  have h₁ := law_multiplier (ρ := ρ) 1 g e
  rw [h,map_one,inner_zero_left] at h₁
  have h₂ : ∫ x, ‖g x‖^2 ∂cyclicLaw ρ e = 0 := by
    have h₃ : ∫ x, (1 : C(X,ℂ)) x*((‖g x‖^2:ℝ):ℂ) ∂cyclicLaw ρ e =
        ((∫ x, ‖g x‖^2 ∂cyclicLaw ρ e : ℝ):ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ fun x => by simp)
    rw [h₃] at h₁
    exact_mod_cast h₁.symm
  have h₃ : Continuous fun x => ‖g x‖^2 := g.continuous.norm.pow 2
  have h₄ := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖g x‖)
    (h₃.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp h₂
  exact h₄.mono fun x hx => by
    have : ‖g x‖^2 = 0 := hx
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

namespace Sites

/-- The translation by a cell is the power of the translation by one site. -/
lemma cell_phase (h : Sites E R j m f) (A : Model E R ρ) (he : e = ∑ a : Fin m, f (a.val:ℤ)) :
    ∀ᵐ w ∂cyclicLaw ρ e, A.space (-1) w = Complex.exp ((m*A.rowArg j w:ℝ)*Complex.I) := by
  obtain ⟨P,hP,hρ⟩ := h.power A (-(m:ℤ))
  have h₁ : ρ (A.space (-1) - P) e = 0 := by
    rw [map_sub,he,_root_.sub_apply,map_sum,map_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hρ,A.shift]
    exact sub_eq_zero.mpr ((h.cell _).trans (by rw [sub_eq_add_neg]))
  filter_upwards [null_multiplier _ h₁] with w hw
  have h₂ : A.space (-1) w - P w = 0 := hw
  rw [sub_eq_zero.mp h₂,hP]
  congr 2
  push_cast; ring

/-- The cosine coefficients of the change of the phase in time. -/
lemma phase_cosine {δ : X → ℂ} {k ω : X → ℝ}
    (hi : ∀ (t : ℝ) (x : ℤ), Integrable (fun w => (1 - Real.cos (t*ω w + x*k w))/‖δ w‖^2)
      (cyclicLaw ρ e)) (t : ℝ) (x : ℤ) :
    ∫ w, cos (x*k w)*((1-cos (t*ω w))/‖δ w‖^2) ∂cyclicLaw ρ e =
      (phase ρ e δ k ω t x + phase ρ e δ k ω t (-x))/2 - phase ρ e δ k ω 0 x := by
  unfold phase
  rw [← integral_add (hi _ _) (hi _ _),← integral_div]
  refine Eq.trans ?_ (integral_sub (((hi t x).add (hi t (-x))).div_const 2) (hi 0 x))
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  push_cast
  rw [zero_mul,zero_add,neg_mul,← sub_eq_add_neg,cos_add,cos_sub]; ring

variable (h : Sites E R j m f) (A : Model E R ρ) (he : e = ∑ a : Fin m, f (a.val:ℤ))
  {k ω : X → ℝ} (hk : ∀ w, k w = -A.rowArg j w)
  (hω : ∀ t : ℝ, ∀ᵐ x ∂cyclicLaw ρ e, Complex.exp ((t:ℂ) * ω x * Complex.I) = A.time t x)
  (hi : ∀ (t : ℝ) (x : ℤ), Integrable (fun w => (1 - Real.cos (t*ω w + x*k w))/‖A.delta w‖^2)
    (cyclicLaw ρ e))
include h he hk

lemma delta_zero : ∀ᵐ w ∂cyclicLaw ρ e, sin (k w/2) = 0 → A.delta w = 0 := by
  filter_upwards [h.cell_phase A he] with w hw hs
  have h₁ : |k w| ≤ π := by rw [hk,abs_neg]; exact Complex.abs_arg_le_pi _
  have h₂ : k w = 0 := by
    have h₃ := abs_le.mp h₁
    have := (sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).mp hs
    linarith
  have h₃ : A.rowArg j w = 0 := by rw [hk] at h₂; linarith
  change 1 - A.space (-1) w = 0
  rw [hw,h₃]
  simp

lemma cell_cos (x : ℤ) : ∀ᵐ w ∂cyclicLaw ρ e,
    cos (x*Complex.arg (A.space (-1) w)) = cos ((x*m:ℤ)*k w) := by
  filter_upwards [h.cell_phase A he] with w hw
  have h₁ : Complex.exp ((Complex.arg (A.space (-1) w):ℝ)*Complex.I) = A.space (-1) w := by
    have h₂ := Complex.norm_mul_exp_arg_mul_I (A.space (-1) w)
    rwa [A.space_unit,Complex.ofReal_one,one_mul] at h₂
  have h₂ := congrArg (fun z : ℂ => (z^x).re) (h₁.trans hw)
  simp only [← Complex.exp_int_mul] at h₂
  rw [show (x:ℂ)*((Complex.arg (A.space (-1) w):ℝ)*Complex.I) =
      ((x*Complex.arg (A.space (-1) w):ℝ):ℂ)*Complex.I by push_cast; ring,
    show (x:ℂ)*((m*A.rowArg j w:ℝ)*Complex.I) = ((x*(m*A.rowArg j w):ℝ):ℂ)*Complex.I by
      push_cast; ring,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_re] at h₂
  rw [h₂,hk,← cos_neg]
  congr 1; push_cast; ring

include hω hi

/-- **The variance at a site as a Fourier series.** The coefficients of the variance of the
integrated current in the momentum of a site are integrals over the spectral law of a cell. -/
theorem coefficients {Y : Correlation} {Z : Spectrum} (hf : Y.HasTransform Z.S)
    (hY : ∀ t x, Y.C t x = (⟪f 0,E.U t (f x)⟫_ℂ).re) (t : ℝ) (x : ℤ) :
    ∫ w, cos (x*k w)*((1-cos (t*ω w))/‖A.delta w‖^2) ∂cyclicLaw ρ e =
      Y.χ/(4*π)*∫ p, cos (x*p)*Z.variance p t ∂circleMeasure := by
  have hkm : Measurable k := by
    rw [show k = fun w => -A.rowArg j w from funext hk]
    exact (A.rowArg_measurable j).neg
  have hint : Integrable (fun w => (1-cos (t*ω w))/‖A.delta w‖^2) (cyclicLaw ρ e) :=
    (hi t 0).congr (ae_of_all _ fun w => by simp)
  have hcoef (x : ℤ) := phase_cosine hi t x
  have hdiff (s : ℝ) (x : ℤ) := h.difference A he hk hω hi s x
  have hpz (x : ℤ) : phase ρ e A.delta k ω 0 (-x) = phase ρ e A.delta k ω 0 x := by
    unfold phase
    simp only [zero_mul,zero_add,Int.cast_neg,neg_mul,cos_neg]
  have hC (x : ℤ) : Y.C 0 (-x) = Y.C 0 x := by
    rw [hY,hY,← hdiff,← hdiff,hpz,show -x+1 = -(x-1) by ring,show -x-1 = -(x+1) by ring,hpz,hpz]
    ring
  have hside (x : ℤ) : ∫ w, cos (x*k w)*((2-2*cos (k w))*((1-cos (t*ω w))/‖A.delta w‖^2))
      ∂cyclicLaw ρ e = -(Y.χ/2*(Y.change t x + Y.change t (-x))) := by
    have h₁ := second_coefficients hint hkm x
    rw [hcoef,hcoef,hcoef] at h₁
    have h₂ := hdiff t x
    have h₃ := hdiff t (-x)
    have h₄ := hdiff 0 x
    rw [← hY] at h₂ h₃ h₄
    rw [show -x+1 = -(x-1) by ring,show -x-1 = -(x+1) by ring] at h₃
    have hχ := Y.χ_pos.ne'
    have h₅ : Y.χ/2*(Y.change t x + Y.change t (-x)) =
        (Y.C t x + Y.C t (-x))/2 - Y.C 0 x := by
      unfold Correlation.change
      rw [hC]; field_simp; ring
    rw [h₅]
    linarith
  have hvar := Y.variance_integrable hf t
  have key := cosine_unique (μ := cyclicLaw ρ e) (ν := circleMeasure) (θ := k) (φ := fun p => p)
    (g := fun p => Y.χ/(4*π)*Z.variance p t) hkm measurable_id hint (hvar.const_mul _)
    ((h.delta_zero A he hk).mono fun w hw hs => by rw [hw hs]; simp)
    (by
      have h₁ : ∀ᵐ p ∂circleMeasure, p ≠ 0 := ae_restrict_of_ae (Measure.ae_ne volume 0)
      filter_upwards [h₁,ae_restrict_mem measurableSet_Ioc] with p hp hm hs
      refine absurd ?_ hp
      have := (sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos,hm.1]) (by linarith [pi_pos,hm.2])).mp hs
      linarith)
    (fun x => by
      rw [hside]
      have h₁ := Y.variance_coefficient hf t x
      have h₂ : ∫ p, cos (x*p)*((2-2*cos p)*(Y.χ/(4*π)*Z.variance p t)) ∂circleMeasure =
          Y.χ/(4*π)*∫ p, cos (x*p)*((2-2*cos p)*Z.variance p t) ∂circleMeasure := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun p => by simp only; ring)
      rw [h₂,h₁]
      field_simp
      ring) x
  rw [key,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p => by simp only; ring)

end Sites

/-- The translations in terms of the phase of the translation by one cell. -/
lemma Model.space_exp (A : Model E R ρ) (x : ℤ) (w : X) :
    A.space x w = Complex.exp ((-(x*Complex.arg (A.space (-1) w)):ℝ)*Complex.I) := by
  have hexp : Complex.exp ((Complex.arg (A.space (-1) w):ℝ)*Complex.I) = A.space (-1) w := by
    have h₂ := Complex.norm_mul_exp_arg_mul_I (A.space (-1) w)
    rwa [A.space_unit,Complex.ofReal_one,one_mul] at h₂
  have h₁ := A.fourier_angle x w
  have h₂ := A.fourier_angle (-1) w
  rw [← hexp] at h₂
  rw [← h₁]
  have h₃ : fourier x (A.angle w) = (fourier (-1) (A.angle w))^(-x) := by
    rw [fourier_apply,fourier_apply,← Circle.coe_zpow,← AddCircle.toCircle_zsmul]
    congr 2
    rw [smul_smul]; congr 1; ring
  rw [h₃,h₂,← Complex.exp_int_mul]
  congr 1; push_cast; ring

lemma Model.delta_sq (A : Model E R ρ) (w : X) :
    ‖A.delta w‖^2 = 2-2*cos (Complex.arg (A.space (-1) w)) := by
  change ‖1 - A.space (-1) w‖^2 = _
  have h := A.space_exp (-1) w
  obtain ⟨θ,hθ⟩ : ∃ θ, θ = Complex.arg (A.space (-1) w) := ⟨_,rfl⟩
  rw [← hθ] at h ⊢
  rw [h,show -(((-1:ℤ):ℝ)*θ) = θ by push_cast; ring,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  nlinarith [sin_sq_add_cos_sq θ]

/-- The two-point function of a cell as an integral over the spectral law. -/
lemma Model.two_point (A : Model E R ρ) {ω : X → ℝ}
    (hω : ∀ t : ℝ, ∀ᵐ x ∂cyclicLaw ρ e, Complex.exp ((t:ℂ) * ω x * Complex.I) = A.time t x)
    {Y : Correlation} (hY : ∀ t x, Y.C t x = (⟪e,E.T x (E.U t e)⟫_ℂ).re) (s : ℝ) (x : ℤ) :
    ∫ w, cos (s*ω w - x*Complex.arg (A.space (-1) w)) ∂cyclicLaw ρ e = Y.C s x := by
  have hfin : IsFiniteMeasure (cyclicLaw ρ e) := by unfold cyclicLaw; infer_instance
  have h₁ := integral_cyclicLaw ρ e (A.space x * A.time s)
  rw [map_mul] at h₁
  change _ = ⟪e,ρ (A.space x) (ρ (A.time s) e)⟫_ℂ at h₁
  rw [A.evolution,A.shift] at h₁
  rw [hY]
  change _ = (⟪e,(E.T x).toContinuousLinearMap (E.U s e)⟫_ℂ).re
  rw [← h₁]
  have h₂ : Integrable (fun w => (A.space x * A.time s) w) (cyclicLaw ρ e) :=
    (integrable_const (1:ℝ)).mono' (A.space x * A.time s).continuous.measurable.aestronglyMeasurable
      (ae_of_all _ fun w => by
        change ‖A.space x w * A.time s w‖ ≤ 1
        rw [norm_mul,A.space_unit,A.time_norm,one_mul])
  refine Eq.trans ?_ (integral_re h₂)
  refine integral_congr_ae ((hω s).mono fun w hw => ?_)
  change cos (s*ω w - x*Complex.arg (A.space (-1) w)) = (A.space x w * A.time s w).re
  have h₃ := A.space_exp x w
  obtain ⟨θ,hθ⟩ : ∃ θ, θ = Complex.arg (A.space (-1) w) := ⟨_,rfl⟩
  rw [← hθ] at h₃ ⊢
  rw [← hw,h₃,← Complex.exp_add,
    show ((-(x*θ):ℝ):ℂ)*Complex.I + (s:ℂ)*ω w*Complex.I =
      ((s*ω w - x*θ:ℝ):ℂ)*Complex.I by push_cast; ring,Complex.exp_ofReal_mul_I_re]

/-- **The variance at a cell as a Fourier series.** -/
theorem Model.coefficients (A : Model E R ρ) {ω : X → ℝ} (hωm : Measurable ω)
    (hω : ∀ t : ℝ, ∀ᵐ x ∂cyclicLaw ρ e, Complex.exp ((t:ℂ) * ω x * Complex.I) = A.time t x)
    (he : e ∈ E.core) {Y : Correlation} {Z : Spectrum} (hf : Y.HasTransform Z.S)
    (hY : ∀ t x, Y.C t x = (⟪e,E.T x (E.U t e)⟫_ℂ).re) {t : ℝ}
    (hint : Integrable (fun w => (1-cos (t*ω w))/‖A.delta w‖^2) (cyclicLaw ρ e)) (x : ℤ) :
    ∫ w, cos (x*Complex.arg (A.space (-1) w))*((1-cos (t*ω w))/‖A.delta w‖^2) ∂cyclicLaw ρ e =
      Y.χ/(4*π)*∫ p, cos (x*p)*Z.variance p t ∂circleMeasure := by
  have hfin : IsFiniteMeasure (cyclicLaw ρ e) := by unfold cyclicLaw; infer_instance
  obtain ⟨θ,hθ⟩ : ∃ θ : X → ℝ, θ = fun w => Complex.arg (A.space (-1) w) := ⟨_,rfl⟩
  have hθm : Measurable θ := by
    rw [hθ]; exact Complex.measurable_arg.comp (A.space (-1)).continuous.measurable
  have hdelta (w) : ‖A.delta w‖^2 = 2-2*cos (θ w) := by rw [hθ]; exact A.delta_sq w
  have hlaw (s : ℝ) (x : ℤ) : ∫ w, cos (s*ω w - x*θ w) ∂cyclicLaw ρ e = Y.C s x := by
    rw [hθ]; exact A.two_point hω hY s x
  have hci (s : ℝ) (x : ℤ) : Integrable (fun w => cos (s*ω w - x*θ w)) (cyclicLaw ρ e) :=
    (integrable_const (1:ℝ)).mono' (measurable_cos.comp ((hωm.const_mul s).sub
      (hθm.const_mul _))).aestronglyMeasurable (ae_of_all _ fun w => abs_cos_le_one _)
  have hC (x : ℤ) : Y.C 0 (-x) = Y.C 0 x := by
    rw [← hlaw,← hlaw]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [zero_mul,Int.cast_neg,neg_mul]
    rw [zero_sub,zero_sub,cos_neg]
  have hvar := Y.variance_integrable hf t
  have key := cosine_unique (μ := cyclicLaw ρ e) (ν := circleMeasure) (θ := θ) (φ := fun p => p)
    (g := fun p => Y.χ/(4*π)*Z.variance p t) hθm measurable_id hint (hvar.const_mul _)
    (ae_of_all _ fun w hs => by
      have h₁ : ‖A.delta w‖^2 = 0 := by
        rw [hdelta,show θ w = 2*(θ w/2) by ring,cos_two_mul,cos_sq',hs]; ring
      rw [h₁,div_zero])
    (by
      have h₁ : ∀ᵐ p ∂circleMeasure, p ≠ 0 := ae_restrict_of_ae (Measure.ae_ne volume 0)
      filter_upwards [h₁,ae_restrict_mem measurableSet_Ioc] with p hp hm hs
      refine absurd ?_ hp
      have := (sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos,hm.1]) (by linarith [pi_pos,hm.2])).mp hs
      linarith)
    (fun x => by
      have h₁ := Y.variance_coefficient hf t x
      have h₂ : ∫ p, cos (x*p)*((2-2*cos p)*(Y.χ/(4*π)*Z.variance p t)) ∂circleMeasure =
          Y.χ/(4*π)*∫ p, cos (x*p)*((2-2*cos p)*Z.variance p t) ∂circleMeasure := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun p => by simp only; ring)
      rw [h₂,h₁]
      have h₃ : ∫ w, cos (x*θ w)*((2-2*cos (θ w))*((1-cos (t*ω w))/‖A.delta w‖^2))
          ∂cyclicLaw ρ e = Y.C 0 x - (Y.C t x + Y.C t (-x))/2 := by
        rw [← hlaw,← hlaw,← hlaw,← integral_add (hci _ _) (hci _ _),← integral_div]
        refine Eq.trans ?_ (integral_sub (hci 0 x) (((hci t x).add (hci t (-x))).div_const 2))
        refine integral_congr_ae ((A.momentum_null_core he).mono fun w hw => ?_)
        have h₄ : ‖A.delta w‖^2 ≠ 0 := by positivity
        simp only
        rw [← hdelta,mul_div_cancel₀ _ h₄]
        push_cast
        rw [zero_mul,zero_sub,cos_neg,neg_mul,sub_neg_eq_add,cos_sub,cos_add]; ring
      rw [h₃]
      have hχ := Y.χ_pos.ne'
      unfold Correlation.change
      rw [hC]
      field_simp
      ring) x
  rw [hθ] at key
  rw [key,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p => by simp only; ring)

end Kpz.ThermalPressure.Joint

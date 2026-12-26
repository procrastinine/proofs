import Kpz.ThermalTransport.Asymmetry
import Kpz.ThermalTransport.Correlation

/-!
# The odd part of the correlation function

The Fourier transform of a real correlation function has an imaginary part when the dynamics is not
symmetric under reflections. It is the sine transform of the charge spectrum. By the conservation
law it is the sum of a drift, which is the mean frequency times the time, and of the asymmetry. The
drift is of the second order in the momentum as soon as the variance of the integrated current grows
more slowly than the square of the time (`drift_quadratic`), because then the correlation function
has no mean velocity.
-/

noncomputable section

open Real MeasureTheory Set Filter Kpz.Setting
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

namespace Correlation
variable (Y : Correlation)

/-- The imaginary part of the space-time Fourier identity. -/
def HasSine (S : ℝ → Measure ℝ) : Prop :=
  ∀ k t : ℝ, (∫ ω : ℝ, sin (ω*t) ∂S k) = -(∑' x : ℤ, sin (k*x) * Y.C t x) / Y.χ

theorem summable_sin (k t : ℝ) : Summable fun x : ℤ => sin (k*x) * Y.C t x :=
  Summable.of_norm_bounded (Y.summable_abs t) fun x => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)

lemma summable_first (t : ℝ) : Summable fun x : ℤ => (x:ℝ) * Y.C t x :=
  Summable.of_norm_bounded (Y.summable t) fun x => by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    nlinarith [sq_abs (x:ℝ),sq_nonneg (|(x:ℝ)|-1),abs_nonneg (x:ℝ)]

lemma sin_linear (y : ℝ) : |sin y - y| ≤ 2*y^2 := by
  have hy := sq_nonneg y
  rcases le_total |y| 1 with h | h
  · have h₂ := Real.sin_bound h
    have h₃ : |sin y - y| ≤ |sin y - (y - y^3/6)| + |y^3/6| := by
      calc _ = |(sin y - (y - y^3/6)) + -(y^3/6)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have h₄ : |y|^5 ≤ y^2 := by
      rw [← sq_abs y]; exact pow_le_pow_of_le_one (abs_nonneg y) h (by norm_num)
    have h₅ : |y^3/6| ≤ y^2/6 := by
      rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 6),← sq_abs y]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one (abs_nonneg y) h (by norm_num)) (by norm_num)
    linarith
  · have h₂ : |y| ≤ y^2 := by rw [← sq_abs y]; exact le_self_pow₀ h two_ne_zero
    linarith [abs_sub (sin y) y,abs_sin_le_one y]

/-- The sine transform at a small momentum is linear up to an error of the second order. -/
lemma sine_linear (t : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℝ,
    |(∑' x : ℤ, sin (k*x) * Y.C t x) - k*∑' x : ℤ, (x:ℝ) * Y.C t x| ≤ B*k^2 := by
  refine ⟨∑' x : ℤ, (1+(x:ℝ)^2)*|Y.C t x| *2,tsum_nonneg fun x => by positivity,fun k => ?_⟩
  rw [← tsum_mul_left,← (Y.summable_sin k t).tsum_sub ((Y.summable_first t).mul_left k),
    ← tsum_mul_right,← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (((Y.summable t).mul_right 2).mul_right (k^2)).hasSum fun x => ?_
  rw [← mul_assoc,← sub_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  have h₁ := mul_le_mul_of_nonneg_right (sin_linear (k*x)) (abs_nonneg (Y.C t x))
  refine h₁.trans ?_
  have h₂ : 0 ≤ k^2*|Y.C t x| := by positivity
  linarith [show (1+(x:ℝ)^2)*|Y.C t x| *2*k^2 =
    2*(k^2*|Y.C t x|) + 2*(k*x)^2*|Y.C t x| by ring]

end Correlation

/-- The space-time Fourier transform of a correlation function, divided by the susceptibility. -/
def Correlation.wave (Y : Correlation) (k t : ℝ) : ℂ := (∑' x : ℤ, ph k x*(Y.C t x : ℂ))/Y.χ

namespace Charge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Equilibrium H} (A : Charge E)

/-- The imaginary part of the space-time Fourier identity for a charge. -/
theorem sine_transform : A.correlation.HasSine A.spectrum.symm.S := by
  intro k t
  rw [integral_sin_eq_im_charFun,A.fourier,Complex.div_ofReal_im]
  congr 1
  rw [show ∀ z : ℂ, z.im = Complex.imCLM z from fun z => rfl,
    Complex.imCLM.map_tsum (A.summable_wave k t),← tsum_neg]
  refine tsum_congr fun x => ?_
  change (ph k x * (A.correlation.C t x : ℂ)).im = _
  have h₃ : ph k x = Complex.exp ((-(k*x):ℝ)*Complex.I) := by
    unfold ph; congr 1; push_cast; ring
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,h₃,
    Complex.exp_ofReal_mul_I_im,sin_neg]
  ring

lemma wave_re (k t : ℝ) : (A.correlation.wave k t).re = ∫ ω, cos (ω*t) ∂A.spectrum.symm.S k := by
  rw [integral_cos_eq_re_charFun,A.fourier]; rfl

lemma wave_im (k t : ℝ) : (A.correlation.wave k t).im = ∫ ω, sin (ω*t) ∂A.spectrum.symm.S k := by
  rw [integral_sin_eq_im_charFun,A.fourier]; rfl

end Charge

namespace Spectrum
variable (X : Spectrum)

/-- The sine transform is bounded by the variance. -/
lemma sine_variance {A : ℝ} (hA : ∀ k, (X.S k).real univ ≤ A) (k t : ℝ) :
    (∫ ω, sin (ω*t) ∂X.S k)^2 ≤ A*(Dk k^2*X.variance k t) := by
  have hs : Integrable (fun ω : ℝ => sin (ω*t)^2) (X.S k) :=
    (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω => by
      rw [norm_of_nonneg (sq_nonneg _)]; exact sin_sq_le_one _)
  have hc : Integrable (fun ω : ℝ => 1 - cos (ω*t)) (X.S k) :=
    (integrable_const (1:ℝ)).sub ((integrable_const (1:ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun ω => abs_cos_le_one _))
  have h₁ : (∫ ω, sin (ω*t) ∂X.S k)^2 ≤ (X.S k).real univ*∫ ω, sin (ω*t)^2 ∂X.S k := by
    obtain ⟨m,hm⟩ : ∃ m, m = ∫ ω, sin (ω*t) ∂X.S k := ⟨_,rfl⟩
    obtain ⟨M,hM⟩ : ∃ M, M = (X.S k).real univ := ⟨_,rfl⟩
    obtain ⟨V,hV⟩ : ∃ V, V = ∫ ω, sin (ω*t)^2 ∂X.S k := ⟨_,rfl⟩
    have hM₀ : 0 ≤ M := by rw [hM]; exact measureReal_nonneg
    have hq (c : ℝ) : 0 ≤ V - 2*c*m + c^2*M := by
      have h₂ : 0 ≤ ∫ ω, (sin (ω*t) - c)^2 ∂X.S k := integral_nonneg fun ω => sq_nonneg _
      have h₃ : ∫ ω, (sin (ω*t) - c)^2 ∂X.S k = V - 2*c*m + c^2*M := by
        have h₄ : (fun ω : ℝ => (sin (ω*t) - c)^2) =
            ((fun ω => sin (ω*t)^2) - fun ω => 2*c*sin (ω*t)) + fun _ => c^2 := by
          funext ω; simp only [Pi.add_apply,Pi.sub_apply]; ring
        rw [h₄,integral_add' (hs.sub ((X.sine_integrable k t).const_mul _)) (integrable_const _),
          integral_sub' hs ((X.sine_integrable k t).const_mul _),integral_const_mul,integral_const,
          smul_eq_mul,hV,hm,hM]
        ring
      linarith
    rw [← hm,← hM,← hV]
    rcases hM₀.eq_or_lt with h | h
    · rw [← h,zero_mul]
      by_contra hne
      have hm₀ : m ≠ 0 := by rintro rfl; simp at hne
      have h₂ := hq ((V+1)/(2*m))
      have h₃ : 2*((V+1)/(2*m))*m = V+1 := by field_simp
      rw [← h,h₃] at h₂
      linarith
    · have h₂ := hq (m/M)
      have h₃ : V - 2*(m/M)*m + (m/M)^2*M = (M*V - m^2)/M := by field_simp; ring
      rw [h₃] at h₂
      have h₄ := (le_div_iff₀ h).mp h₂
      linarith
  have h₂ : ∫ ω, sin (ω*t)^2 ∂X.S k ≤ 2*X.departure k t := by
    have h₃ := integral_mono hs (hc.const_mul 2) (fun ω => by
      have := sin_sq_add_cos_sq (ω*t)
      nlinarith [sq_nonneg (1 - cos (ω*t))])
    rw [integral_const_mul] at h₃
    exact h₃
  rw [X.departure_variance] at h₂
  have h₃ : 0 ≤ ∫ ω, sin (ω*t)^2 ∂X.S k := integral_nonneg fun ω => sq_nonneg _
  refine h₁.trans (mul_le_mul (hA k) (h₂.trans (le_of_eq (by ring))) h₃ ?_)
  exact measureReal_nonneg.trans (hA k)

/-- **The drift is of the second order in the momentum** if the variance grows more slowly than the
square of the time. -/
theorem drift_quadratic {Y : Correlation} (hY : Y.HasSine X.S)
    (hV : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ k, |k| ≤ π → X.variance k T ≤ ε*T^2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k, |k| ≤ π → |∫ ω, ω ∂X.S k| ≤ B*k^2 := by
  obtain ⟨M,hM₀,hM⟩ := X.asymmetry_bounded
  obtain ⟨A,hA⟩ := X.spinBound
  have hA₀ : 0 ≤ A := measureReal_nonneg.trans (hA 0)
  obtain ⟨B,hB₀,hB⟩ := Y.sine_linear 1
  have hχ := Y.χ_pos
  obtain ⟨m₁,hm₁⟩ : ∃ m, m = (∑' x : ℤ, (x:ℝ)*Y.C 1 x)/Y.χ := ⟨_,rfl⟩
  have hDk (k : ℝ) : Dk k^2 ≤ k^2 := _root_.Kpz.Dk_sq_le k
  have hasym (k T : ℝ) : |Dk k^2/2*X.asymmetry k T| ≤ T^2*M*k^2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ Dk k^2/2)]
    have h₁ := hM k T
    have h₂ : 0 ≤ T^2*M := by positivity
    calc _ ≤ k^2/2*(T^2*M) := by
          have := hDk k
          gcongr
      _ ≤ _ := by linarith [mul_nonneg h₂ (sq_nonneg k)]
  obtain ⟨B₁,hB₁⟩ : ∃ B₁, B₁ = B/Y.χ + M := ⟨_,rfl⟩
  have hB₁₀ : 0 ≤ B₁ := by rw [hB₁]; positivity
  have hlin (k : ℝ) : |(∫ ω, ω ∂X.S k) + k*m₁| ≤ B₁*k^2 := by
    have h₁ := X.asymmetry_drift k 1
    rw [one_mul,hY k 1] at h₁
    have h₂ : (∫ ω, ω ∂X.S k) + k*m₁ = Dk k^2/2*X.asymmetry k 1 -
        ((∑' x : ℤ, sin (k*x) * Y.C 1 x) - k*∑' x : ℤ, (x:ℝ) * Y.C 1 x)/Y.χ := by
      rw [h₁,hm₁]; field_simp; ring
    rw [h₂]
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos hχ]
    have h₃ := div_le_div_of_nonneg_right (hB k) hχ.le
    have h₄ := hasym k 1
    rw [hB₁]
    linarith [show (B/Y.χ + M)*k^2 = 1^2*M*k^2 + B*k^2/Y.χ by field_simp; ring]
  -- the mean velocity vanishes
  have hm : m₁ = 0 := by
    refine abs_nonpos_iff.mp (le_of_forall_pos_le_add fun δ hδ => ?_)
    rw [zero_add]
    obtain ⟨T,hT,hVT⟩ := hV ((δ/2)^2/(A+1)) (by positivity)
    obtain ⟨R,hR⟩ : ∃ R, R = B₁ + T*M := ⟨_,rfl⟩
    have hR₀ : 0 ≤ R := by rw [hR]; positivity
    obtain ⟨k,hkd⟩ : ∃ k, k = min π (δ/(2*(R+1))) := ⟨_,rfl⟩
    have hk₀ : 0 < k := by rw [hkd]; exact lt_min pi_pos (by positivity)
    have hkπ : |k| ≤ π := by rw [abs_of_pos hk₀,hkd]; exact min_le_left _ _
    have hkR : R*k ≤ δ/2 := by
      have h₁ : k ≤ δ/(2*(R+1)) := by rw [hkd]; exact min_le_right _ _
      calc _ ≤ (R+1)*(δ/(2*(R+1))) := by gcongr; linarith
        _ = _ := by field_simp
    have h₁ : |∫ ω, sin (ω*T) ∂X.S k| ≤ k*(δ/2)*T := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      refine (X.sine_variance hA k T).trans ?_
      have h₂ := hVT k hkπ
      have h₃ := X.variance_nonneg k T
      calc _ ≤ A*(k^2*((δ/2)^2/(A+1)*T^2)) := by
            have := hDk k
            gcongr
        _ = A/(A+1)*(k*(δ/2)*T)^2 := by field_simp
        _ ≤ 1*(k*(δ/2)*T)^2 := by
            gcongr
            exact (div_le_one (by positivity)).mpr (by linarith)
        _ = _ := one_mul _
    have h₂ := X.asymmetry_drift k T
    have h₃ : |T*∫ ω, ω ∂X.S k| ≤ k*(δ/2)*T + T^2*M*k^2 := by
      have h₄ : T*(∫ ω, ω ∂X.S k) = (∫ ω, sin (ω*T) ∂X.S k) + Dk k^2/2*X.asymmetry k T := by
        linarith
      rw [h₄]
      exact (abs_add_le _ _).trans (add_le_add h₁ (hasym k T))
    rw [abs_mul,abs_of_pos hT] at h₃
    have h₄ : |∫ ω, ω ∂X.S k| ≤ k*(δ/2) + T*M*k^2 := by
      refine le_of_mul_le_mul_left (h₃.trans (le_of_eq ?_)) hT
      ring
    have h₅ : k*|m₁| ≤ B₁*k^2 + (k*(δ/2) + T*M*k^2) := by
      have h₆ : k*|m₁| = |((∫ ω, ω ∂X.S k) + k*m₁) - ∫ ω, ω ∂X.S k| := by
        rw [add_sub_cancel_left,abs_mul,abs_of_pos hk₀]
      rw [h₆]
      exact (abs_sub _ _).trans (add_le_add (hlin k) h₄)
    have h₆ : |m₁| ≤ R*k + δ/2 := by
      refine le_of_mul_le_mul_left (h₅.trans (le_of_eq ?_)) hk₀
      rw [hR]; ring
    linarith
  refine ⟨B₁,hB₁₀,fun k _ => ?_⟩
  have := hlin k
  rwa [hm,mul_zero,add_zero] at this

end Spectrum

end Kpz.ThermalTransport

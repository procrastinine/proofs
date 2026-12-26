import Kpz.ThermalTransport.Asymmetry
import Kpz.ThermalPressure.VarianceBound

/-!
# The pair form near a momentum

The pair form combines the variance of the integrated current with its asymmetry. It is the mean of
the square of a combination of two increments (`Charge.pair_phi`), and it is a Lipschitz function
of the momentum. The mean of a narrow hat under the spectral law therefore determines the form at the
centre of the hat (`Model.hat_pair`).
-/

noncomputable section

open Real MeasureTheory Filter Set Kpz.ThermalTransport Kpz.Fibre
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

/-- The integral of a combination of four functions. -/
lemma integral_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g h l : Ω → ℂ} (a b c d : ℂ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (hl : Integrable l μ) :
    Integrable (fun x => a*f x + b*g x + c*h x + d*l x) μ ∧
      ∫ x, (a*f x + b*g x + c*h x + d*l x) ∂μ =
        a*(∫ x, f x ∂μ) + b*(∫ x, g x ∂μ) + c*(∫ x, h x ∂μ) + d*(∫ x, l x ∂μ) := by
  have h₁ := (hf.const_mul a).add (hg.const_mul b)
  have h₂ := h₁.add (hh.const_mul c)
  refine ⟨h₂.add (hl.const_mul d),?_⟩
  refine (integral_add' h₂ (hl.const_mul d)).trans ?_
  rw [integral_add' h₁ (hh.const_mul c),integral_add' (hf.const_mul a) (hg.const_mul b),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul]

namespace Charge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Equilibrium H} (Q : Charge E)

/-- The pair form in terms of the momentum density at three times. -/
theorem pair_phi (k s u : ℝ) : Q.correlation.χ*(Dk k^2/2*Q.spectrum.pair k s u) =
    (2*E.phi Q.q Q.q k 0 + (-1+Complex.I)*E.phi Q.q Q.q k s +
      (-1-Complex.I)*E.phi Q.q Q.q k u + Complex.I*E.phi Q.q Q.q k (u-s)).re := by
  have hχ := Q.correlation.χ_pos
  have hφ (t : ℝ) : E.phi Q.q Q.q k t =
      Q.correlation.χ*∫ ω : ℝ, Complex.exp (t*ω*Complex.I) ∂Q.spectrum.S k := by
    have : (Q.correlation.χ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hχ.ne'
    rw [← charFun_apply_real,Q.spectral_spin,mul_div_cancel₀ _ this]
  have hi (t : ℝ) : Integrable (fun ω : ℝ => Complex.exp (t*ω*Complex.I)) (Q.spectrum.S k) :=
    (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω => by
      rw [show (t:ℂ)*ω*Complex.I = ((t*ω:ℝ):ℂ)*Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  obtain ⟨f,hf⟩ : ∃ f : ℝ → ℂ, f = fun ω : ℝ => 2*Complex.exp ((0:ℝ)*ω*Complex.I) +
      (-1+Complex.I)*Complex.exp (s*ω*Complex.I) + (-1-Complex.I)*Complex.exp (u*ω*Complex.I) +
        Complex.I*Complex.exp ((u-s:ℝ)*ω*Complex.I) := ⟨_,rfl⟩
  obtain ⟨hfi,h₂⟩ := integral_four 2 (-1+Complex.I) (-1-Complex.I) Complex.I (hi 0) (hi s) (hi u)
    (hi (u-s))
  have hfd (ω : ℝ) : 2*Complex.exp ((0:ℝ)*ω*Complex.I) + (-1+Complex.I)*Complex.exp (s*ω*Complex.I) +
      (-1-Complex.I)*Complex.exp (u*ω*Complex.I) +
        Complex.I*Complex.exp ((u-s:ℝ)*ω*Complex.I) = f ω := by rw [hf]
  simp only [hfd] at hfi h₂
  have h₁ : 2*E.phi Q.q Q.q k 0 + (-1+Complex.I)*E.phi Q.q Q.q k s +
      (-1-Complex.I)*E.phi Q.q Q.q k u + Complex.I*E.phi Q.q Q.q k (u-s) =
        Q.correlation.χ*∫ ω, f ω ∂Q.spectrum.S k := by
    rw [h₂,hφ 0,hφ s,hφ u,hφ (u-s)]
    ring
  rw [h₁,Complex.re_ofReal_mul]
  congr 1
  have hre : (∫ ω, f ω ∂Q.spectrum.S k).re = ∫ ω, (f ω).re ∂Q.spectrum.S k := (integral_re hfi).symm
  rw [hre,div_mul_eq_mul_div,Q.spectrum.pair_square,← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  have e (t : ℝ) : Complex.exp (t*ω*Complex.I) = (cos (ω*t):ℂ) + (sin (ω*t):ℂ)*Complex.I := by
    rw [show (t:ℂ)*ω*Complex.I = ((ω*t:ℝ):ℂ)*Complex.I by push_cast; ring,Complex.exp_mul_I]
    push_cast; rfl
  rw [hf]
  simp only
  rw [e,e,e,e,mul_sub ω u s,sin_sub,cos_sub]
  simp only [mul_zero,cos_zero,sin_zero]
  simp only [Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.neg_re,
    Complex.neg_im,Complex.one_re,Complex.one_im,Complex.re_ofNat,Complex.im_ofNat]
  have h₂ := sin_sq_add_cos_sq (ω*s)
  have h₃ := sin_sq_add_cos_sq (ω*u)
  linear_combination h₂/2 + h₃/2

/-- The pair form is a Lipschitz function of the momentum. -/
theorem pair_lipschitz {C : ℝ} {p : ℕ} (hC : 0 ≤ C) (h : E.Tempered Q.j C p) (k l : ℝ) {s u : ℝ}
    (hs : 0 ≤ s) (hu : s ≤ u) : |Q.spectrum.pair k s u - Q.spectrum.pair l s u| ≤
      |k-l| *(5*(2*C/Q.correlation.χ*(1+u)^(p+2))) := by
  have hχ := Q.correlation.χ_pos
  have hmono {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ u) : |k-l| *(2*C/Q.correlation.χ*(1+t)^(p+2)) ≤
      |k-l| *(2*C/Q.correlation.χ*(1+u)^(p+2)) := by gcongr
  have h₁ := (Q.variance_lipschitz hC h k l hs).trans (hmono hs hu)
  have h₂ := (Q.variance_lipschitz hC h k l (hs.trans hu)).trans (hmono (hs.trans hu) le_rfl)
  have h₃ := (Q.asymmetry_lipschitz hC h k l hs).trans (hmono hs hu)
  have h₄ := (Q.asymmetry_lipschitz hC h k l (hs.trans hu)).trans (hmono (hs.trans hu) le_rfl)
  have h₅ := (Q.asymmetry_lipschitz hC h k l (sub_nonneg.mpr hu)).trans
    (hmono (sub_nonneg.mpr hu) (by linarith))
  obtain ⟨z,hz⟩ : ∃ z, z = |k-l| *(2*C/Q.correlation.χ*(1+u)^(p+2)) := ⟨_,rfl⟩
  rw [← hz] at h₁ h₂ h₃ h₄ h₅
  rw [show |k-l| *(5*(2*C/Q.correlation.χ*(1+u)^(p+2))) = 5*z by rw [hz]; ring]
  unfold Spectrum.pair
  have b₁ := abs_le.mp h₁
  have b₂ := abs_le.mp h₂
  have b₃ := abs_le.mp h₃
  have b₄ := abs_le.mp h₄
  have b₅ := abs_le.mp h₅
  rw [abs_le]
  constructor <;> linarith [b₁.1,b₁.2,b₂.1,b₂.2,b₃.1,b₃.2,b₄.1,b₄.2,b₅.1,b₅.2]

end Charge
end Kpz.ThermalTransport

namespace Kpz.ThermalPressure.Joint
open Kpz.ThermalTransport Kpz.Profile Kpz.Profile.Cut Kpz.Setting Kernel

lemma Dk_sq_change (k l : ℝ) : |Dk l^2 - Dk k^2| ≤ |l-k| * (|l|+|k|) := by
  have h₁ : Dk l^2 - Dk k^2 = 4*(sin ((l+k)/2)*sin ((l-k)/2)) := by
    rw [Fibre.Dk_sq,Fibre.Dk_sq]
    have := cos_sub_cos l k
    linear_combination -2*this
  have h₂ := abs_sin_le_abs (x := (l+k)/2)
  have h₃ := abs_sin_le_abs (x := (l-k)/2)
  rw [abs_div,abs_two] at h₂ h₃
  rw [h₁,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  calc _ ≤ 4*((|l|+|k|)/2*(|l-k|/2)) := by
        gcongr
        exact h₂.trans (div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two)
    _ = _ := by ring

/-- A weight on the momenta near `k`, applied to the product of the squared momentum factor and a
Lipschitz function. -/
lemma weight_estimate {g V : ℝ → ℝ} {k h χ V₁ L : ℝ} (hgc : Continuous g) (hg₀ : ∀ l, 0 ≤ g l)
    (harea : ∫ l in (k-π)..(k+π), g l = h)
    (hsupp : ∀ l ∈ Icc (k-π) (k+π), h ≤ |l-k| → g l = 0) (hh : 0 < h) (hk : h ≤ |k|)
    (hχ : 0 < χ) (hV₀ : ∀ l, 0 ≤ V l) (hV : ∀ l, V l ≤ V₁) (hVc : Continuous V)
    (hL : 0 ≤ L) (hlip : ∀ l, |V l - V k| ≤ |l-k| *L) :
    |(∫ l in (k-π)..(k+π), g l*(χ*(Dk l^2/2*V l))) - h*(χ*(Dk k^2/2*V k))| ≤
      h*(χ*(h*(2*|k| *V₁ + k^2*L))) := by
  have hle : k-π ≤ k+π := by linarith [pi_pos]
  have hV₁ : 0 ≤ V₁ := (hV₀ k).trans (hV k)
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = χ*(h*(2*|k| *V₁ + k^2*L)) := ⟨_,rfl⟩
  have hZ₀ : 0 ≤ Z := by rw [hZ]; positivity
  have hpt (l : ℝ) (hl : |l-k| ≤ h) :
      |χ*(Dk l^2/2*V l) - χ*(Dk k^2/2*V k)| ≤ Z := by
    rw [← mul_sub,abs_mul,abs_of_pos hχ,hZ]
    refine mul_le_mul_of_nonneg_left ?_ hχ.le
    have h₁ : Dk l^2/2*V l - Dk k^2/2*V k =
        (Dk l^2 - Dk k^2)/2*V l + Dk k^2/2*(V l - V k) := by ring
    have h₂ := Dk_sq_change k l
    have h₄ : |l| ≤ |k|+h := by
      calc |l| = |k + (l-k)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    have h₅ : Dk k^2 ≤ k^2 := Dk_sq_le k
    rw [h₁]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_div,abs_two,abs_of_nonneg (hV₀ l),
      abs_of_nonneg (by positivity : 0 ≤ Dk k^2/2)]
    have h₆ : |Dk l^2 - Dk k^2|/2*V l ≤ h*(3*|k|)/2*V₁ := by
      have : |Dk l^2 - Dk k^2| ≤ h*(3*|k|) := h₂.trans (by gcongr; linarith)
      exact mul_le_mul (div_le_div_of_nonneg_right this (by norm_num)) (hV l) (hV₀ l)
        (by positivity)
    have h₇ : Dk k^2/2*|V l - V k| ≤ k^2/2*(L*h) := by
      have : |V l - V k| ≤ L*h :=
        (hlip l).trans ((mul_le_mul_of_nonneg_right hl hL).trans_eq (mul_comm _ _))
      gcongr
    have h₈ : 0 ≤ h*|k| *V₁ := by positivity
    have h₉ : 0 ≤ h*(k^2*L) := by positivity
    linarith [show h*(2*|k| *V₁ + k^2*L) = 2*(h*|k| *V₁) + h*(k^2*L) by ring,
      show h*(3*|k|)/2*V₁ = 3/2*(h*|k| *V₁) by ring,show k^2/2*(L*h) = h*(k^2*L)/2 by ring]
  have hci : Continuous fun l => χ*(Dk l^2/2*V l) :=
    continuous_const.mul (((Dk_continuous.pow 2).div_const 2).mul hVc)
  obtain ⟨z,hz⟩ : ∃ z, z = χ*(Dk k^2/2*V k) := ⟨_,rfl⟩
  have h₁ : (∫ l in (k-π)..(k+π), g l*(χ*(Dk l^2/2*V l))) - h*z =
      ∫ l in (k-π)..(k+π), g l*(χ*(Dk l^2/2*V l) - z) := by
    simp only [mul_sub _ _ z]
    refine Eq.trans ?_ (intervalIntegral.integral_sub
      ((hgc.mul hci).intervalIntegrable (μ := volume) (k-π) (k+π))
      ((hgc.mul (continuous_const (y := z))).intervalIntegrable (μ := volume) _ _)).symm
    have h₂ : ∫ l in (k-π)..(k+π), g l*z = h*z := by
      rw [intervalIntegral.integral_mul_const,harea]
    exact congrArg₂ (·-·) rfl h₂.symm
  rw [← hZ,← hz,h₁]
  have h₂ := intervalIntegral.abs_integral_le_integral_abs
    (f := fun l => g l*(χ*(Dk l^2/2*V l) - z)) (μ := volume) hle
  refine h₂.trans ?_
  have h₃ := intervalIntegral.integral_mono_on hle
    (((hgc.mul (hci.sub continuous_const)).abs).intervalIntegrable (μ := volume) _ _)
    ((hgc.mul (continuous_const (y := Z))).intervalIntegrable _ _) (fun l hl => by
      change |g l*(χ*(Dk l^2/2*V l) - z)| ≤ g l*Z
      rw [abs_mul,abs_of_nonneg (hg₀ l)]
      rcases le_total h |l-k| with hk₁ | hk₁
      · rw [hsupp l hl hk₁]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (hg₀ l)
        rw [hz]
        exact hpt l hk₁)
  refine h₃.trans (le_of_eq ?_)
  change ∫ l in (k-π)..(k+π), g l*Z = h*Z
  rw [intervalIntegral.integral_mul_const,harea]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} [MeasurableSpace X] [BorelSpace X] {e : H}

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- The evolution phase at a difference of times. -/
lemma Model.time_difference (A : Model E R ρ) (s u : ℝ) (x : X) :
    A.time (u-s) x = conj (A.time s x)*A.time u x := by
  have h₁ : A.time s*A.time (u-s) = A.time u := A.faithful (by
    rw [map_mul,A.evolution,A.evolution,A.evolution]
    have := E.group.add s (u-s)
    rw [add_sub_cancel] at this
    exact this.symm)
  have h₂ : A.time s x*A.time (u-s) x = A.time u x := congrArg (fun g : C(X,ℂ) => g x) h₁
  have h₃ : A.time s x*conj (A.time s x) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,A.time_norm]; norm_num
  rw [← h₂]
  linear_combination (-A.time (u-s) x)*h₃

/-- **The mean of a narrow hat determines the pair form at its centre.** -/
theorem Model.hat_pair (A : Model E R ρ) (Q : Charge E) {C : ℝ} {p : ℕ} (hC : 0 ≤ C)
    (hj : E.Tempered Q.j C p) {V k h s u : ℝ} (hV : ∀ k, Q.spectrum.pair k s u ≤ V)
    (hh : 0 < h) (hπ : h ≤ π) (hk : h ≤ |k|) (hs : 0 ≤ s) (hu : s ≤ u) :
    |2*π*((∫ x, (A.bump k h x : ℝ)*‖(1 - A.time s x) + Complex.I*(1 - A.time u x)‖^2
        ∂cyclicLaw ρ Q.q)/2) - h*(Q.correlation.χ*(Dk k^2/2*Q.spectrum.pair k s u))| ≤
      h*(Q.correlation.χ*(h*(2*|k| *V + k^2*(5*(2*C/Q.correlation.χ*(1+u)^(p+2)))))) := by
  have hfin : IsFiniteMeasure (cyclicLaw ρ Q.q) := by unfold cyclicLaw; infer_instance
  obtain ⟨g,hgc,hg₀,harea,hsupp,hmean⟩ := A.hat_mean Q.spin (k₀ := k) hh hπ
  have hχ := Q.correlation.χ_pos
  have hu₀ := hs.trans hu
  have h₀ (x : X) : A.time 0 x = 1 := by
    have : A.time 0 = 1 := A.faithful (by rw [A.evolution,E.group.zero,map_one])
    rw [this]; rfl
  have hlip (k l : ℝ) := Q.pair_lipschitz hC hj k l hs hu
  obtain ⟨L,hL⟩ : ∃ L, L = 5*(2*C/Q.correlation.χ*(1+u)^(p+2)) := ⟨_,rfl⟩
  have hL₀ : 0 ≤ L := by rw [hL]; positivity
  rw [← hL] at hlip ⊢
  have hVc : Continuous fun k => Q.spectrum.pair k s u :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L,hL₀⟩) fun k l => by
      rw [Real.dist_eq,Real.dist_eq,mul_comm]; exact hlip k l).continuous
  have hbi (t : ℝ) : Integrable (fun x => ((A.bump k h x : ℝ):ℂ)*A.time t x) (cyclicLaw ρ Q.q) := by
    refine (integrable_const (1:ℝ)).mono' ((Complex.measurable_ofReal.comp
      (measurable_subtype_coe.comp (A.bump_measurable k h))).mul
        (A.time t).continuous.measurable).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul,A.time_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast A.bump_le_one hh x
  have hgi (t : ℝ) : Integrable (fun l => (g l:ℂ)*E.phi Q.q Q.q l t)
      (volume.restrict (Ioc (k-π) (k+π))) :=
    (((Complex.continuous_ofReal.comp hgc).mul (E.continuous_phi Q.spin Q.spin t)).intervalIntegrable
      (μ := volume) (k-π) (k+π)).1
  have hle : k-π ≤ k+π := by linarith [pi_pos]
  obtain ⟨i₁,e₁⟩ := integral_four 2 (-1+Complex.I) (-1-Complex.I) Complex.I (hbi 0) (hbi s) (hbi u)
    (hbi (u-s))
  obtain ⟨i₂,e₂⟩ := integral_four 2 (-1+Complex.I) (-1-Complex.I) Complex.I (hgi 0) (hgi s) (hgi u)
    (hgi (u-s))
  have h₁ : 2*π*((∫ x, (A.bump k h x : ℝ)*‖(1 - A.time s x) + Complex.I*(1 - A.time u x)‖^2
      ∂cyclicLaw ρ Q.q)/2) =
      ∫ l in (k-π)..(k+π), g l*(Q.correlation.χ*(Dk l^2/2*Q.spectrum.pair l s u)) := by
    obtain ⟨F₁,hF₁⟩ : ∃ F : X → ℂ, F = fun x => 2*(((A.bump k h x : ℝ):ℂ)*A.time 0 x) +
        (-1+Complex.I)*(((A.bump k h x : ℝ):ℂ)*A.time s x) +
        (-1-Complex.I)*(((A.bump k h x : ℝ):ℂ)*A.time u x) +
        Complex.I*(((A.bump k h x : ℝ):ℂ)*A.time (u-s) x) := ⟨_,rfl⟩
    obtain ⟨F₂,hF₂⟩ : ∃ F : ℝ → ℂ, F = fun l => 2*((g l:ℂ)*E.phi Q.q Q.q l 0) +
          (-1+Complex.I)*((g l:ℂ)*E.phi Q.q Q.q l s) +
          (-1-Complex.I)*((g l:ℂ)*E.phi Q.q Q.q l u) +
          Complex.I*((g l:ℂ)*E.phi Q.q Q.q l (u-s)) := ⟨_,rfl⟩
    rw [← hF₁] at i₁ e₁
    rw [← hF₂] at i₂ e₂
    have h₂ : (2*π:ℂ)*(∫ x, F₁ x ∂cyclicLaw ρ Q.q) = ∫ l in Ioc (k-π) (k+π), F₂ l := by
      refine (congrArg ((2*π:ℂ)*·) e₁).trans (Eq.trans ?_ e₂.symm)
      simp only [← intervalIntegral.integral_of_le hle,← hmean]
      ring
    have h₃ := congrArg Complex.re h₂
    rw [show (2*π:ℂ) = ((2*π:ℝ):ℂ) by push_cast; ring,Complex.re_ofReal_mul] at h₃
    have h₄ : (∫ x, F₁ x ∂cyclicLaw ρ Q.q).re = ∫ x, (F₁ x).re ∂cyclicLaw ρ Q.q :=
      (integral_re i₁).symm
    have h₅ : (∫ l in Ioc (k-π) (k+π), F₂ l).re = ∫ l in Ioc (k-π) (k+π), (F₂ l).re :=
      (integral_re i₂).symm
    rw [h₄,h₅] at h₃
    rw [intervalIntegral.integral_of_le hle,← integral_div]
    refine (congrArg (2*π*·) (integral_congr_ae (ae_of_all _ fun x => ?_))).trans
      (h₃.trans (integral_congr_ae (ae_of_all _ fun l => ?_)))
    · change (A.bump k h x : ℝ)*‖(1 - A.time s x) + Complex.I*(1 - A.time u x)‖^2/2 = (F₁ x).re
      rw [hF₁]
      simp only
      rw [show 2*(((A.bump k h x : ℝ):ℂ)*A.time 0 x) +
          (-1+Complex.I)*(((A.bump k h x : ℝ):ℂ)*A.time s x) +
          (-1-Complex.I)*(((A.bump k h x : ℝ):ℂ)*A.time u x) +
          Complex.I*(((A.bump k h x : ℝ):ℂ)*A.time (u-s) x) = ((A.bump k h x : ℝ):ℂ)*
          (2*A.time 0 x + (-1+Complex.I)*A.time s x + (-1-Complex.I)*A.time u x +
            Complex.I*A.time (u-s) x) by ring,Complex.re_ofReal_mul,mul_div_assoc,h₀,
        A.time_difference]
      congr 1
      have n₁ := A.time_norm s x
      have n₂ := A.time_norm u x
      obtain ⟨a,ha⟩ : ∃ a, a = A.time s x := ⟨_,rfl⟩
      obtain ⟨b,hb⟩ : ∃ b, b = A.time u x := ⟨_,rfl⟩
      rw [← ha] at n₁ ⊢
      rw [← hb] at n₂ ⊢
      have m₁ : a.re*a.re + a.im*a.im = 1 := by
        rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,n₁]; norm_num
      have m₂ : b.re*b.re + b.im*b.im = 1 := by
        rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,n₂]; norm_num
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp only [Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,Complex.sub_re,
        Complex.sub_im,Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,Complex.one_re,
        Complex.one_im,Complex.re_ofNat,Complex.im_ofNat,Complex.conj_re,Complex.conj_im]
      linear_combination (m₁ + m₂)/2
    · rw [hF₂]
      simp only
      rw [Q.pair_phi,← Complex.re_ofReal_mul]
      congr 1; ring
  rw [h₁]
  exact weight_estimate hgc hg₀ harea hsupp hh hk hχ (fun l => (Q.spectrum.pair_bounds l s u).1) hV
    hVc hL₀ fun l => hlip l k

end Kpz.ThermalPressure.Joint

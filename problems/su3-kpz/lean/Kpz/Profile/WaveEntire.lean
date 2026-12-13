import Kpz.Profile.WaveResolution

/-!
# A Bernstein bound for differences of resolved waves

After the uniform limit is known, the suprema of successive approximation
errors are small on the entire real axis. To propagate this smallness to
derivatives, apply the maximum principle on a half disk after multiplying
by a complex exponential. The growth estimate for the holomorphic quotient
controls the semicircle at large radius. Only the real-axis bound remains.
-/
noncomputable section
open Real Metric Set Filter MeasureTheory
open scoped Topology
namespace Kpz.Profile

/-- A cosine quotient on a rescaled grid. The parameter R bounds the
largest frequency after rescaling. -/
def FiniteWave (g : ℝ → ℝ) (R : ℝ) : Prop :=
  Continuous g ∧ ∃ (n : ℕ) (u : ℕ → ℝ) (a : ℝ), 0 < a ∧ n*a ≤ R ∧
    (∀ y, |cosinePolynomial n u y| ≤ 2) ∧
    ∀ p, p^2*g p = cosinePolynomial n u 0 - cosinePolynomial n u (a*p)

/-- An entire extension with exponential type at most R and quadratic
decay along the real line. -/
def EntireWave (g : ℝ → ℝ) (R : ℝ) : Prop :=
  ∃ (F : ℂ → ℂ) (C : ℝ), 0 < C ∧ Differentiable ℂ F ∧
    (∀ p : ℝ, F p = (g p:ℂ)) ∧ (∀ z, ‖z‖^2 * ‖F z‖ ≤ C * exp (R * |z.im|))

variable {f g : ℝ → ℝ} {R S B C : ℝ}

theorem FiniteWave.entire (h : FiniteWave g R) : EntireWave g R := by
  obtain ⟨hg,n,u,a,ha,hn,hb,he⟩ := h
  obtain ⟨F,hF,hf,hu⟩ := cosine_quotient_extension hb
  let G := fun z : ℂ => (a:ℂ)^2 * F (a*z)
  have hd : Differentiable ℂ G := by unfold G; fun_prop
  refine ⟨G,4,by norm_num,hd,?_,?_⟩
  · have hne : ∀ᵐ p : ℝ, p ≠ 0 := by rw [ae_iff]; simp
    have hreal : (fun p : ℝ => G p) =ᵐ[volume] (fun p : ℝ => (g p:ℂ)) := by
      filter_upwards [hne] with p hp
      have h₁ := congrArg Complex.ofReal (he p)
      rw [Complex.ofReal_mul,Complex.ofReal_pow, ← hf] at h₁
      apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hp))
      rw [h₁,Complex.ofReal_mul,mul_pow]
      unfold G
      ring
    have ht := Measure.eq_of_ae_eq hreal (hd.continuous.comp Complex.continuous_ofReal)
      (Complex.continuous_ofReal.comp hg)
    exact congrFun ht
  · intro z
    have h₁ := hu (a*z)
    rw [norm_mul,mul_pow,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,add_zero,abs_mul,abs_of_pos ha,← mul_assoc (n:ℝ)] at h₁
    unfold G
    rw [norm_mul,norm_pow,← mul_assoc, mul_comm (‖z‖^2)]
    exact h₁.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hn (abs_nonneg _))) (by norm_num))

theorem EntireWave.increase (h : EntireWave g R) (hr : R ≤ S) : EntireWave g S := by
  obtain ⟨F,C,hC,hF,he,hb⟩ := h
  refine ⟨F,C,hC,hF,he,fun z => (hb z).trans ?_⟩
  gcongr

theorem EntireWave.sub (hf : EntireWave f R) (hg : EntireWave g R) :
    EntireWave (fun p => f p - g p) R := by
  obtain ⟨F,C,hC,hF,hf,bf⟩ := hf
  obtain ⟨G,D,hD,hG,hg,bg⟩ := hg
  refine ⟨fun z => F z-G z,C+D,by positivity,hF.sub hG,fun p => ?_,fun z => ?_⟩
  · simp only [hf,hg,Complex.ofReal_sub]
  · refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg ‖z‖)).trans ?_
    rw [mul_add,add_mul]
    exact add_le_add (bf z) (bg z)

private lemma upper_half_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hC : 0 < C) (hB : 0 < B)
    (hg : ∀ z, ‖z‖^2*‖F z‖ ≤ C*exp (R*|z.im|))
    (hb : ∀ p : ℝ, ‖F p‖ ≤ B) (z : ℂ) (hz : 0 ≤ z.im) :
    ‖F z‖ ≤ exp (R*z.im)*B := by
  let G := fun w : ℂ => Complex.exp ((R:ℂ)*w*Complex.I) * F w
  have hd : Differentiable ℂ G := by unfold G; fun_prop
  have he (w : ℂ) : ‖G w‖ = (exp (R*w.im))⁻¹ * ‖F w‖ := by
    unfold G
    rw [norm_mul,Complex.norm_exp,Complex.mul_I_re,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,zero_mul,add_zero,exp_neg]
  let a := ‖z‖ + 1 + C/B
  have ha : 0 < a := by unfold a; positivity
  have ha' : C ≤ a^2*B := by
    have h₁ : 1 ≤ a := by unfold a; linarith [norm_nonneg z,show 0 < C/B by positivity]
    have h₂ : C/B ≤ a := by unfold a; linarith [norm_nonneg z]
    exact (div_le_iff₀ hB).mp (h₂.trans (by nlinarith))
  let H := {w : ℂ | 0 ≤ w.im}
  have hH : IsClosed H := isClosed_le continuous_const Complex.continuous_im
  rw [← inv_mul_le_iff₀ (exp_pos _), ← he]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset (inter_subset_left (s := ball (0:ℂ) a) (t := H))) hd.diffContOnCl
  · intro w hw
    rcases frontier_inter_subset _ _ hw with ⟨hw₁,hw₂⟩ | ⟨_,hw₂⟩
    · rw [frontier_ball _ ha.ne',mem_sphere,dist_zero_right] at hw₁
      have hi : 0 ≤ w.im := hH.closure_subset hw₂
      have ht := hg w
      rw [hw₁,abs_of_nonneg hi] at ht
      rw [he,inv_mul_le_iff₀ (exp_pos _)]
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
      exact ht.trans ((mul_le_mul_of_nonneg_right ha' (exp_pos _).le).trans_eq (by ring))
    · have hi : w.im = 0 := by
        apply le_antisymm _ (show 0 ≤ w.im from hH.frontier_subset hw₂)
        by_contra! hp
        have hu : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
        exact hw₂.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset
          (hu.mem_nhds hp) (fun y hy => (show 0 < y.im from hy).le)))
      have hre : w = (w.re:ℂ) := by rw [Complex.ext_iff]; simp [hi]
      rw [he,hi,mul_zero,exp_zero,inv_one,one_mul]
      exact hre.symm ▸ hb w.re
  · apply subset_closure
    exact ⟨by rw [mem_ball,dist_zero_right]; unfold a; linarith [show 0 < C/B by positivity],hz⟩

/-- The real-axis sup bound times the frequency controls the Lipschitz
constant, independently of the growth constant in the complex plane. -/
theorem EntireWave.variation (h : EntireWave g R) (hR : 0 < R) (hB : 0 < B)
    (hb : ∀ p, |g p| ≤ B) (p y : ℝ) :
    |g p - g y| ≤ 3*R*B*|p-y| := by
  obtain ⟨F,C,hC,hF,he,hg⟩ := h
  have hr (p : ℝ) : ‖F p‖ ≤ B := by
    rw [he, Complex.norm_real,Real.norm_eq_abs]
    exact hb p
  have hz (z : ℂ) : ‖F z‖ ≤ exp (R*|z.im|)*B := by
    rcases le_total 0 z.im with hp|hp
    · rw [abs_of_nonneg hp]
      exact upper_half_bound hF hC hB hg hr z hp
    · have hneg := upper_half_bound (R := R) (F := fun w => F (-w))
        (by fun_prop) hC hB
        (fun w => by simpa only [norm_neg,Complex.neg_im,abs_neg] using hg (-w))
        (fun p => by simpa only [Complex.ofReal_neg] using hr (-p)) (-z) (by simpa)
      simpa only [neg_neg,Complex.neg_im,abs_of_nonpos hp] using hneg
  have hder (p : ℝ) : HasDerivAt g (deriv F (p:ℂ)).re p := by
    have h' := (hF p).hasDerivAt.real_of_complex
    simpa only [he,Complex.ofReal_re] using h'
  have hh (p : ℝ) : |deriv g p| ≤ 3*R*B := by
    have h₁ (z : ℂ) (hmem : z ∈ sphere (p:ℂ) R⁻¹) : ‖F z‖ ≤ 3*B := by
      rw [mem_sphere,dist_eq_norm] at hmem
      have hi : |z.im| ≤ R⁻¹ := by
        simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
          (Complex.abs_im_le_norm (z-p)).trans_eq hmem
      have hu : R*|z.im| ≤ 1 :=
        (mul_le_mul_of_nonneg_left hi hR.le).trans_eq (mul_inv_cancel₀ hR.ne')
      exact (hz z).trans (mul_le_mul_of_nonneg_right
        ((exp_le_exp.mpr hu).trans Real.exp_one_lt_three.le) hB.le)
    rw [(hder p).deriv]
    exact (Complex.abs_re_le_norm _).trans
      ((Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
        hF.diffContOnCl h₁).trans_eq (by rw [div_inv_eq_mul]; ring))
  have ht := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun p _ => (hder p).differentiableAt)
    (fun p _ => by simpa only [Real.norm_eq_abs] using hh p) (mem_univ y) (mem_univ p)
  simpa only [Real.norm_eq_abs] using ht

end Kpz.Profile

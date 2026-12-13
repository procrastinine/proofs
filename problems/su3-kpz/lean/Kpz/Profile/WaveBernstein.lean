import Kpz.Profile.Wave

/-!
# A derivative estimate for even trigonometric polynomials

To divide a cosine polynomial by the squared wavevector at the origin, take
its second divided difference. This entire function is bounded on a strip
by the maximum modulus principle applied twice, first to a polynomial on
the unit disc and then to the divided difference near zero. Cauchy's estimate
then gives a cubic power of the degree, without summing absolute coefficients.
-/
noncomputable section
open Real Metric Set Filter
open scoped Topology
namespace Kpz.Profile

/-- A real even trigonometric polynomial of degree at most n. -/
def cosinePolynomial (n : ℕ) (u : ℕ → ℝ) (k : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), u j * cos (j*k)

private def extension (n : ℕ) (u : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n+1), (u j : ℂ) * Complex.cos (j*z)

private def cleared (n : ℕ) (u : ℕ → ℝ) (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n+1), (u j : ℂ) * ((w^(n+j) + w^(n-j)) / 2)

variable {n : ℕ} {u : ℕ → ℝ}

private lemma extension_real (n : ℕ) (u : ℕ → ℝ) (k : ℝ) :
    extension n u k = (cosinePolynomial n u k : ℂ) := by
  simp [extension, cosinePolynomial]

private lemma extension_even (n : ℕ) (u : ℕ → ℝ) : Function.Even (extension n u) := by
  intro z
  simp [extension, mul_neg]

private lemma cleared_exp (n : ℕ) (u : ℕ → ℝ) (z : ℂ) :
    cleared n u (Complex.exp (z * Complex.I)) =
      Complex.exp (z * Complex.I)^n * extension n u z := by
  rw [cleared, extension, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [pow_add, pow_sub₀ _ (Complex.exp_ne_zero _) hj', Complex.cos, neg_mul, mul_assoc,
    Complex.exp_neg, Complex.exp_nat_mul]
  ring

private lemma disc_bound {f : ℂ → ℂ} {R B : ℝ} (hR : 0 < R) (hf : Differentiable ℂ f)
    (hb : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ B) {w : ℂ} (hw : ‖w‖ ≤ R) : ‖f w‖ ≤ B := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0:ℂ)) (r := R))
    hf.diffContOnCl
  · rw [frontier_ball _ hR.ne']
    intro z hz
    exact hb z (by simpa only [mem_sphere, dist_zero_right] using hz)
  · rw [closure_ball _ hR.ne', mem_closedBall, dist_zero_right]
    exact hw

private lemma cleared_bound (hb : ∀ k : ℝ, |cosinePolynomial n u k| ≤ 2)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖cleared n u w‖ ≤ 2 := by
  apply disc_bound zero_lt_one (by unfold cleared; fun_prop) _ hw
  intro z hz
  obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff z).mp hz
  rw [cleared_exp, norm_mul, norm_pow, hz, one_pow, one_mul, extension_real,
    Complex.norm_real, Real.norm_eq_abs]
  exact hb θ

private lemma strip_bound (hn : 0 < n) (hb : ∀ k : ℝ, |cosinePolynomial n u k| ≤ 2)
    {z : ℂ} (hz : |z.im| ≤ (n:ℝ)⁻¹) : ‖extension n u z‖ ≤ 6 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hu (w : ℂ) (hw : 0 ≤ w.im) (hw' : w.im ≤ (n:ℝ)⁻¹) : ‖extension n u w‖ ≤ 6 := by
    have h₀ : ‖Complex.exp (w * Complex.I)‖ ≤ 1 := by
      rw [Complex.norm_exp, Complex.mul_I_re, Real.exp_le_one_iff]
      exact neg_nonpos.mpr hw
    have hu' := cleared_bound hb h₀
    rw [cleared_exp, norm_mul, norm_pow, Complex.norm_exp, Complex.mul_I_re, ← Real.exp_nat_mul,
      mul_neg, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hu'
    have hw₁ : (n:ℝ) * w.im ≤ 1 := by
      simpa only [mul_inv_cancel₀ hn'.ne'] using mul_le_mul_of_nonneg_left hw' hn'.le
    linarith only [hu', Real.exp_le_exp.mpr hw₁, Real.exp_one_lt_three]
  rcases le_total 0 z.im with hp | hp
  · exact hu z hp (abs_le.mp hz).2
  · rw [← extension_even n u z]
    exact hu (-z) (by simpa) (by rw [Complex.neg_im, ← abs_of_nonpos hp]; exact hz)

/-- Twice taking the divided difference extends (Y(0) − Y(z))/z² holomorphically. -/
private def quotient (f : ℂ → ℂ) (z : ℂ) : ℂ := -dslope (dslope f 0) 0 z

private lemma quotient_identity {f : ℂ → ℂ} (he : Function.Even f) (z : ℂ) :
    z^2 * quotient f z = f 0 - f z := by
  have hd : deriv f 0 = 0 := by
    have hg := deriv_comp_neg f 0
    rw [show (fun x => f (-x)) = f from funext he, neg_zero] at hg
    exact CharZero.eq_neg_self_iff.mp hg
  have h₁ := sub_smul_dslope f 0 z
  have h₂ := sub_smul_dslope (dslope f 0) 0 z
  rw [sub_zero, smul_eq_mul] at h₁
  rw [sub_zero, smul_eq_mul, dslope_same, hd, sub_zero] at h₂
  rw [quotient, sq, mul_neg, mul_assoc, h₂, h₁, neg_sub]

private lemma quotient_differentiable (n : ℕ) (u : ℕ → ℝ) :
    Differentiable ℂ (quotient (extension n u)) := by
  have hf : Differentiable ℂ (extension n u) := by unfold extension; fun_prop
  intro z
  exact (((hf.analyticAt z).dslope 0).dslope 0).differentiableAt.neg

private lemma quotient_strip (hn : 0 < n) (hb : ∀ k : ℝ, |cosinePolynomial n u k| ≤ 2)
    {z : ℂ} (hz : |z.im| ≤ (n:ℝ)⁻¹) : ‖quotient (extension n u) z‖ ≤ 12 * (n:ℝ)^2 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have h₀ := strip_bound hn hb (z := 0) (by simp)
  have hout (w : ℂ) (hw : |w.im| ≤ (n:ℝ)⁻¹) (hR : (n:ℝ)⁻¹ ≤ ‖w‖) :
      ‖quotient (extension n u) w‖ ≤ 12 * (n:ℝ)^2 := by
    have hu := norm_sub_le (extension n u 0) (extension n u w)
    rw [← quotient_identity (extension_even n u), norm_mul, norm_pow] at hu
    have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hR 2)
      (norm_nonneg (quotient (extension n u) w))
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at hl
    have hx := mul_le_mul_of_nonneg_left (hu.trans (show ‖extension n u 0‖ + ‖extension n u w‖ ≤ 12
      by linarith only [h₀, strip_bound hn hb hw])) (sq_nonneg (n:ℝ))
    linarith only [hl, hx]
  rcases le_total (n:ℝ)⁻¹ ‖z‖ with h | h
  · exact hout _ hz h
  · apply disc_bound (by positivity) (quotient_differentiable n u) _ h
    exact fun w hw => hout w ((Complex.abs_im_le_norm w).trans_eq hw) hw.ge

/-- A bound uniform in the coefficients. The value of g at the origin is
chosen by the holomorphic extension. -/
theorem cosine_quotient_derivative (hn : 0 < n)
    (hb : ∀ k : ℝ, |cosinePolynomial n u k| ≤ 2) :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧
      (∀ k : ℝ, k^2 * g k = cosinePolynomial n u 0 - cosinePolynomial n u k) ∧
      (∀ k : ℝ, |deriv g k| ≤ 12 * (n:ℝ)^3) := by
  let f := quotient (extension n u)
  have hf : Differentiable ℂ f := quotient_differentiable n u
  have hd (k : ℝ) := (hf k).hasDerivAt.real_of_complex
  refine ⟨fun k => (f k).re, fun k => (hd k).differentiableAt, ?_, ?_⟩
  · intro k
    have h := quotient_identity (extension_even n u) k
    rw [← Complex.ofReal_zero, extension_real, extension_real] at h
    rw [← Complex.ofReal_pow] at h
    simpa only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, f] using congrArg Complex.re h
  · intro k
    rw [(hd k).deriv]
    have hn' : 0 < (n:ℝ) := by positivity
    have hb' (z : ℂ) (hz : z ∈ sphere (k:ℂ) (n:ℝ)⁻¹) : ‖f z‖ ≤ 12 * (n:ℝ)^2 := by
      apply quotient_strip hn hb
      rw [mem_sphere, dist_eq_norm] at hz
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
        (Complex.abs_im_le_norm (z - k)).trans_eq hz
    exact (Complex.abs_re_le_norm _).trans
      ((Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
        hf.diffContOnCl hb').trans_eq (by rw [div_inv_eq_mul]; ring))

/-- The holomorphic extension on the whole plane. Its growth exponent
records the degree without a factor depending on the coefficients. -/
theorem cosine_quotient_extension (hb : ∀ k : ℝ, |cosinePolynomial n u k| ≤ 2) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ p : ℝ, (p:ℂ)^2 * F p =
        ((cosinePolynomial n u 0 - cosinePolynomial n u p:ℝ):ℂ)) ∧
      ∀ z : ℂ, ‖z‖^2 * ‖F z‖ ≤ 4 * exp (n * |z.im|) := by
  refine ⟨quotient (extension n u), quotient_differentiable n u, fun p => ?_, fun z => ?_⟩
  · rw [quotient_identity (extension_even n u), ← Complex.ofReal_zero, extension_real,
      extension_real, Complex.ofReal_sub]
  have h₀ : ‖extension n u 0‖ ≤ 2 := by
    simpa only [Complex.ofReal_zero] using
      (show ‖extension n u ((0:ℝ):ℂ)‖ ≤ 2 by
        rw [extension_real,Complex.norm_real,Real.norm_eq_abs]; exact hb 0)
  have h₁ (w : ℂ) (hw : 0 ≤ w.im) : ‖extension n u w‖ ≤ 2 * exp (n * w.im) := by
    have h₂ : ‖Complex.exp (w * Complex.I)‖ ≤ 1 := by
      rw [Complex.norm_exp,Complex.mul_I_re,Real.exp_le_one_iff]
      exact neg_nonpos.mpr hw
    have h₃ := cleared_bound hb h₂
    rw [cleared_exp, norm_mul, norm_pow, Complex.norm_exp, Complex.mul_I_re, ← exp_nat_mul,
      mul_neg, exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_comm] at h₃
    exact h₃
  have h₂ : ‖extension n u z‖ ≤ 2 * exp (n * |z.im|) := by
    rcases le_total 0 z.im with hz|hz
    · rw [abs_of_nonneg hz]
      exact h₁ z hz
    · rw [← extension_even n u z, abs_of_nonpos hz]
      exact h₁ (-z) (by simpa)
  rw [← norm_pow, ← norm_mul, quotient_identity (extension_even n u)]
  exact (norm_sub_le _ _).trans (by
    linarith only [h₀,h₂,Real.one_le_exp_iff.mpr (by positivity : 0 ≤ (n:ℝ)*|z.im|)])

end Kpz.Profile

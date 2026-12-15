module

public import Kpz.Profile.WaveFrequencyFinitePartFourier

/-!
# Homogeneous kernels in frequency tests

A nonnegative kernel with one finite weighted integral pairs with an
integral of Schwartz functions. The same calculation applies both
before and after subtracting the quadratic polynomial of the test.
The scale conversions below keep the gain in momentum unchanged.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter SchwartzMap

namespace Kpz.Profile.Frequency.FinitePart

/-- Integrate a transform represented by a nonnegative kernel. The
Schwartz weight itself can change sign. -/
theorem kernel_pairing {H Q : ℝ → ℝ} {g : 𝓢(ℝ,ℝ)} {p s M : ℝ}
    (hq : Measurable Q) (hn : ∀ t, 0 ≤ Q t) (hp : 0 ≤ p)
    (hk : ∀ t : ℝ, Integrable (fun u : ℝ => Q (u*t) * |u|^s) ∧
      (∫ u : ℝ, Q (u*t) * |u|^s) = |t|^p * M)
    (hg : ∀ u : ℝ, H u = ∫ ξ, g ξ * Q (u*(2*π*ξ))) :
    Integrable (fun u => H u * |u|^s) ∧
    (∫ u, H u * |u|^s) = (∫ ξ, g ξ * |2*π*ξ|^p) * M := by
  let f (ξ u : ℝ) := g ξ * (Q (u*(2*π*ξ)) * |u|^s)
  have he (u : ℝ) : (∫ ξ, f ξ u) = H u * |u|^s := by
    simp_rw [f,← mul_assoc (g _)]
    rw [integral_mul_const,hg]
  have hi : Integrable (Function.uncurry f) (volume.prod volume) := by
    apply (integrable_prod_iff (by
      apply Measurable.aestronglyMeasurable
      dsimp [Function.uncurry,f]
      fun_prop)).mpr
    constructor
    · filter_upwards with ξ
      exact (hk (2*π*ξ)).1.const_mul (g ξ)
    apply ((integrable_moment g hp).mul_const M).congr
    filter_upwards with ξ
    have hv (u : ℝ) : ‖f ξ u‖ = |g ξ| * (Q (u*(2*π*ξ)) * |u|^s) := by
      unfold f
      rw [norm_mul (g ξ),Real.norm_eq_abs,Real.norm_of_nonneg
        (mul_nonneg (hn _) (by positivity))]
    simp only [Function.uncurry,hv]
    rw [integral_const_mul,(hk (2*π*ξ)).2,mul_assoc]
  refine ⟨hi.integral_prod_right.congr (.of_forall he),?_⟩
  simp_rw [← he]
  rw [← integral_integral_swap hi]
  simp_rw [f,integral_const_mul,(hk _).2,← mul_assoc (g _)]
  rw [integral_mul_const]

theorem integrate_power {p : ℝ} (hp : 0 ≤ p) {D : ℝ → ℝ}
    (h : ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |D t| ≤ c * |t|^p) (g : 𝓢(ℝ,ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |∫ ξ, g ξ * D (r*(2*π*ξ))| ≤ C * |r|^p := by
  obtain ⟨c,hc,hg⟩ := h
  refine ⟨c * (∫ ξ, |g ξ| * |2*π*ξ|^p),by
    exact mul_nonneg hc.le (integral_nonneg fun ξ => by positivity),fun r => ?_⟩
  have hi := ((integrable_moment g hp).const_mul c).mul_const (|r|^p)
  rw [← Real.norm_eq_abs,← integral_const_mul,← integral_mul_const]
  apply norm_integral_le_of_norm_le hi
  filter_upwards with ξ
  rw [Real.norm_eq_abs,abs_mul]
  apply (mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)).trans_eq
  rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  ring

lemma scale_factor (k : ℝ) : |(|k|^(3/2:ℝ))|^(4/3:ℝ) = k^2 := by
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg k) _),
    ← Real.rpow_mul (abs_nonneg _),show (3/2:ℝ)*(4/3) = 2 by norm_num,Real.rpow_two,sq_abs]

lemma momentum_error {F : ℝ → ℝ} {A B C ε : ℝ}
    (h : ∀ r : ℝ, |F r - A * |r|^(4/3:ℝ) - B * |r|^(8/3:ℝ)| ≤ C * |r|^(2+2*ε/3))
    (k : ℝ) (hk : k ≠ 0) :
    |F (|k|^(3/2:ℝ)) / k^2 - A - B*k^2| ≤ C * |k|^(1+ε) := by
  have hr := h (|k|^(3/2:ℝ))
  rw [scale_factor,show (8/3:ℝ) = (4/3:ℝ)*(2:ℕ) by norm_num,
    Real.rpow_mul_natCast (abs_nonneg _),scale_factor,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg k) _),← Real.rpow_mul (abs_nonneg _),
    show (3/2:ℝ)*(2+2*ε/3) = (1+ε)+2 by ring,
    Real.rpow_add (abs_pos.mpr hk),Real.rpow_two,sq_abs,← mul_assoc C] at hr
  rw [div_sub' (pow_ne_zero 2 hk),div_sub' (pow_ne_zero 2 hk),
    abs_div,abs_of_pos (sq_pos_of_ne_zero hk)]
  apply (div_le_iff₀ (sq_pos_of_ne_zero hk)).mpr
  convert hr using 2
  ring

lemma cutoff_error {C s T E : ℝ} (hT : 0 < T) (h : |E| ≤ C * |T⁻¹|^(2+s)) :
    |E / (T⁻¹)^2| ≤ C * T^(-s) := by
  rw [abs_div,abs_of_pos (sq_pos_of_ne_zero (inv_ne_zero hT.ne'))]
  apply (div_le_iff₀ (sq_pos_of_ne_zero (inv_ne_zero hT.ne'))).mpr
  apply h.trans_eq
  rw [abs_of_pos (inv_pos.mpr hT),Real.rpow_add (inv_pos.mpr hT),
    Real.rpow_two,Real.inv_rpow hT.le,Real.rpow_neg hT.le]
  ring

end Kpz.Profile.Frequency.FinitePart

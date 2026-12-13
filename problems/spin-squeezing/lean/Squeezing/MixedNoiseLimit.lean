module

public import Squeezing.MixedNoiseExpansion

@[expose] public section

/-!
# Optimal noisy twisting on the cubic time scale

Let the angle be asymptotic to $aN^{-2/3}$ and let the Gaussian
variance be $c_N N x_N^2$ with $c_N\to c$. A single limit formula
works for every normalization $z_N$ for which both $z_N/N^{2/3}$
and $z_N c_N$ converge. The readout that attains the leading term
depends only on the averaged covariance.
-/

noncomputable section
namespace Squeezing.MixedNoise

open Mixed Filter OAT CubicTime Exchange ChainOperators
open scoped Topology NNReal

variable {μ P C z : ℕ → ℝ} {D : ℕ → ℝ≥0} {p a c l b : ℝ}
  {w : (n : ℕ) → Config (n+2) → ℝ}

theorem ratio_limit (h : Window μ a) (ha : 0 < a) (hP : Tendsto P atTop (𝓝 p))
    (hp : 0 < p) (hC : Tendsto C atTop (𝓝 c)) (hc : 0 ≤ c)
    (hD : ∀ n, (D n:ℝ) = C n * particles n * μ n^2)
    (hl : Tendsto (fun n => z n/scale n^2) atTop (𝓝 l))
    (hb : Tendsto (fun n => z n*C n) atTop (𝓝 b)) (k : ℝ) :
    Tendsto (fun n => z n * (det n (P n) (μ n) (D n) /
      ((k+excess n (P n) (μ n) (D n))*contrast n (P n) (μ n) (D n)^2))) atTop
      (𝓝 ((l*coefficient p a+b/p^2)/(1+c))) := by
  have hd := scaled_det_limit h ha hP hC hD hl hb
  have hA := diagonal_limit h ha hP hC hD k
  have hM := contrast_limit h hP (small_variance h hC hD)
  have ht := hd.div (hA.mul (hM.pow 2)) (by positivity)
  rw [show (l*(1+p^2*a^6/6)+b*(p*a)^2)/((1+c)*(p*a)^2*p^2) =
      (l*coefficient p a+b/p^2)/(1+c) by unfold coefficient; field_simp] at ht
  apply ht.congr'
  filter_upwards with n
  have hs := scale_positive n
  simp only [Pi.div_apply,div_eq_mul_inv,mul_inv,inv_inv]
  field_simp

theorem optimum (h : Window μ a) (ha : 0 < a) (hP : Tendsto P atTop (𝓝 p))
    (hp : 0 < p) (hC : Tendsto C atTop (𝓝 c)) (hc : 0 ≤ c)
    (hD : ∀ n, (D n:ℝ) = C n * particles n * μ n^2)
    (hl : Tendsto (fun n => z n/scale n^2) atTop (𝓝 l))
    (hb : Tendsto (fun n => z n*C n) atTop (𝓝 b))
    (hz : ∀ᶠ n in atTop, 0 ≤ z n)
    (hw : ∀ᶠ n in atTop, Signs (w n) (P n) ∧ P n^2 ≤ 1) :
    Tendsto (fun n => z n * cost (common (D n) (mixture (w n) (μ n)))) atTop
      (𝓝 ((l*coefficient p a+b/p^2)/(1+c))) := by
  have ht := (contrast_limit h hP (small_variance h hC hD)).eventually (eventually_gt_nhds hp)
  have hu := ratio_limit h ha hP hp hC hc hD hl hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hu 2) (hu 1)
  · filter_upwards [ht,hw,hz] with n hn hw' hz'
    exact mul_le_mul_of_nonneg_left (bounds hw'.1 hw'.2 hn.ne').1 hz'
  · filter_upwards [ht,hw,hz] with n hn hw' hz'
    exact mul_le_mul_of_nonneg_left (bounds hw'.1 hw'.2 hn.ne').2 hz'

theorem sharp_readout (h : Window μ a) (ha : 0 < a) (hP : Tendsto P atTop (𝓝 p))
    (hp : 0 < p) (hC : Tendsto C atTop (𝓝 c)) (hc : 0 ≤ c)
    (hD : ∀ n, (D n:ℝ) = C n * particles n * μ n^2)
    (hl : Tendsto (fun n => z n/scale n^2) atTop (𝓝 l))
    (hb : Tendsto (fun n => z n*C n) atTop (𝓝 b))
    (hz : ∀ᶠ n in atTop, 0 < z n)
    (hw : ∀ᶠ n in atTop, Signs (w n) (P n) ∧ P n^2 ≤ 1)
    {L U : ℝ} (hL : L < (l*coefficient p a+b/p^2)/(1+c))
    (hU : (l*coefficient p a+b/p^2)/(1+c) < U) :
    ∀ᶠ n in atTop,
      let ρ := common (D n) (mixture (w n) (μ n))
      p*particles n/4 ≤ mean ρ (jx (n+2)) ∧
      Witness ρ (U/z n) ∧ ∀ q, Witness ρ q → L/z n < q := by
  have ht := contrast_limit h hP (small_variance h hC hD)
  have hu := ratio_limit h ha hP hp hC hc hD hl hb
  filter_upwards [hw,hz,ht.eventually (eventually_gt_nhds (half_lt_self hp)),
    (hu 1).eventually (eventually_lt_nhds hU),
    (hu 2).eventually (eventually_gt_nhds hL)] with n hn hz' hm hr hl'
  have hpos := (half_pos hp).trans hm
  dsimp only
  refine ⟨?_,(trial hn.1 hn.2 hpos.ne').mono ?_,fun q hq => ?_⟩
  · rw [mean_x hn.1]
    linarith only [mul_le_mul_of_nonneg_left hm.le (size_pos n).le]
  · rw [le_div_iff₀ hz',mul_comm]
    exact hr.le
  · apply lt_of_lt_of_le _ (obstruction hn.1 hq)
    rwa [div_lt_iff₀ hz',mul_comm]

end Squeezing.MixedNoise

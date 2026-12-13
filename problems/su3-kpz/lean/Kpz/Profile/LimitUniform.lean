import Kpz.Profile.LimitSmoothing
import Kpz.Profile.LimitDyadic

/-!
# From averaged control to uniform convergence

The Fourier error may grow as any fixed polynomial. A sufficiently small
positive exponent in the resolution estimate allows smoothing on a scale much
shorter than the inverse derivative bound. After removing the smoothing,
the elementary tail estimate for the physical waves treats the remaining
momenta, including the moving endpoints.
-/
noncomputable section
open Real Matrix MeasureTheory Filter Set
open scoped Topology
namespace Kpz.Profile

/-- A polynomial bound on the Fourier error between comparable scales. -/
def FourierComparison (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (c B : ℝ), 0 < c ∧ 0 < B ∧ ∀ᶠ N : ℝ in atTop,
    ∀ M : ℝ, N ≤ M → M ≤ 2*N → ∀ x : ℝ,
      ‖spectrum (F N) x - spectrum (F M) x‖ ≤ B * N^(-c) * (1 + |x|^m)

/-- The resolution estimate for the quotient at one scale. -/
def ResolutionAt (f : ℝ → ℝ) (N α A : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, Differentiable ℝ g ∧
    (∀ p : ℝ, |p| ≤ N^(1/10:ℝ) → |f p - g p| ≤ A * N^(-(α/2))) ∧
    (∀ p : ℝ, |deriv g p| ≤ A * N^(48*α))

/-- Differentiable approximations with arbitrarily small growth exponents. -/
def Resolution (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1/100 → ∃ A : ℝ, 0 < A ∧
    ∀ᶠ N : ℝ in atTop, ResolutionAt (F N) N α A

private lemma resolution_oscillation {f : ℝ → ℝ} {N M α A p z : ℝ}
    (ha : 0 < α) (ha' : α < 1/100) (hA : 0 < A) (hN : 1 ≤ N)
    (hlarge : 2 ≤ N^(1/10:ℝ)) (hM : N ≤ M) (hM' : M ≤ 2*N)
    (hr : ResolutionAt f M α A) (hp : |p| ≤ N^(1/10:ℝ) / 2) (hz : |z| ≤ N^(-(60*α))) :
    |f p - f (p + z)| ≤ 4*A * N^(-(α/2)) := by
  obtain ⟨g, hg, hclose, hder⟩ := hr
  have hn := zero_lt_one.trans_le hN
  have hmn := Real.rpow_le_rpow hn.le hM (by norm_num : (0:ℝ) ≤ 1/10)
  have hz' := hz.trans (Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith))
  have hp' : |p + z| ≤ M^(1/10:ℝ) := (abs_add_le _ _).trans (by linarith)
  have hdiff : |g p - g (p+z)| ≤ A * M^(48*α) * |z| := by
    have hu := convex_univ (𝕜 := ℝ) (E := ℝ)
    have h := hu.norm_image_sub_le_of_norm_deriv_le (fun x _ => hg x)
      (fun x _ => by simpa only [Real.norm_eq_abs] using hder x) (mem_univ (p+z)) (mem_univ p)
    simpa only [Real.norm_eq_abs, sub_add_cancel_left, abs_neg] using h
  have hm : M^(48*α) ≤ 2 * N^(48*α) := by
    apply (Real.rpow_le_rpow (hn.le.trans hM) hM' (by positivity : 0 ≤ 48*α)).trans
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hn.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 48*α ≤ 1 by linarith)
  have hg' : |g p - g (p+z)| ≤ 2*A * N^(-(α/2)) := by
    apply hdiff.trans
    calc _ ≤ A * (2*N^(48*α)) * N^(-(60*α)) := by gcongr
      _ = 2*A * N^(48*α + -(60*α)) := by rw [Real.rpow_add hn]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
        (by positivity)
  have hm' := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hn hM (by linarith : -(α/2) ≤ 0)) hA.le
  have h₁ := (hclose p (by linarith)).trans hm'
  have h₂ := (hclose _ hp').trans hm'
  exact (abs_sub_le _ (g p) _).trans (by
    linarith only [h₁, h₂, hg', abs_sub_le (g p) (g (p+z)) (f (p+z)), abs_sub_comm (g (p+z)) (f (p+z))])

private lemma resolution_width {N α c : ℝ} {m : ℕ} (hN : 1 ≤ N)
    (hmc : 60*α*((m:ℝ)+1) + α/2 ≤ c) :
    N^(-c) / (N^(-(60*α)))^(m+1) ≤ N^(-(α/2)) := by
  have hn := zero_lt_one.trans_le hN
  rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_sub hn]
  apply Real.rpow_le_rpow_of_exponent_le hN
  push_cast
  linarith

private lemma outer_error {f : ℝ → ℝ} {N α p : ℝ} (ha' : α < 1/100)
    (hN : 1 ≤ N) (hp : N^(1/10:ℝ) / 2 < |p|) (hf : 0 ≤ f p) (ht : p^2 * f p ≤ 8) :
    f p ≤ 32 * N^(-(α/2)) := by
  have hn := zero_lt_one.trans_le hN
  have hsq := pow_le_pow_left₀ (by positivity) hp.le 2
  rw [sq_abs, div_pow, ← Real.rpow_mul_natCast hn.le] at hsq
  calc _ ≤ 32 * N^(-((1/10:ℝ)*(2:ℕ))) := by
          rw [Real.rpow_neg hn.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          linarith only [mul_le_mul_of_nonneg_right hsq hf, ht]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.rpow_le_rpow_of_exponent_le hN
      push_cast
      linarith

open Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

private lemma comparable_waves (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (htr : trace q = 0) (hFourier : FourierComparison (wave q)) (hreg : Resolution (wave q)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℝ in atTop, ∀ M : ℝ, N ≤ M → M ≤ 2*N →
      ∀ p : ℝ, |wave q N p - wave q M p| ≤ C * N^(-c) := by
  obtain ⟨m, c, B, hc, hB, hspec⟩ := hFourier
  let α : ℝ := min (1/200) (c / (61*((m:ℝ)+1)))
  have ha : 0 < α := by unfold α; positivity
  have ha' : α < 1/100 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hmc : 60*α*((m:ℝ)+1) + α/2 ≤ c := by
    have he : α * (61*((m:ℝ)+1)) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith only [he, ha, mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) m)]
  obtain ⟨A, hA, hr⟩ := hreg α ha ha'
  obtain ⟨K, hK, hsm⟩ := smoothing_estimate m
  obtain ⟨N₀, h₀⟩ := eventually_atTop.mp hr
  refine ⟨α/2, 8*A + K*B + 32, by positivity, by positivity, ?_⟩
  filter_upwards [hspec, eventually_ge_atTop N₀, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ) < 1/10 by norm_num)).eventually_ge_atTop 2]
    with N hspecN hN₀ hN hlarge M hM hM' p
  have hn := zero_lt_one.trans_le hN
  have hm := hn.trans_le hM
  by_cases hp : |p| ≤ N^(1/10:ℝ) / 2
  · let f := fun z => wave q N z - wave q M z
    have hi : Integrable f := (wave_integrable hH h0 htr N).sub (wave_integrable hH h0 htr M)
    have hdiff : ∀ x, ‖spectrum f x‖ ≤ B * N^(-c) * (1 + |x|^m) := by
      intro x
      rw [spectrum_sub (wave_integrable hH h0 htr N) (wave_integrable hH h0 htr M)]
      exact hspecN M hM hM' x
    have ho : ∀ z : ℝ, |z| ≤ N^(-(60*α)) → |f p - f (p+z)| ≤ 8*A * N^(-(α/2)) := by
      intro z hz
      have hu := resolution_oscillation ha ha' hA hN hlarge le_rfl (by linarith)
        (h₀ N hN₀) hp hz
      have hv := resolution_oscillation ha ha' hA hN hlarge hM hM' (h₀ M (hN₀.trans hM)) hp hz
      unfold f
      rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans (by linarith only [hu, hv])
    apply (hsm hi (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith))
      (by positivity) hdiff ho).trans
    have hwidth := mul_le_mul_of_nonneg_left
      (resolution_width hN hmc) (show 0 ≤ K*B by positivity)
    rw [mul_div_assoc]
    linarith only [hwidth, Real.rpow_pos_of_pos hn (-(α/2))]
  · have hu := outer_error ha' hN (not_le.mp hp) (wave_nonneg q N p) (wave_tail hd hH h0 htr hn p)
    have hv := outer_error ha' hN (not_le.mp hp) (wave_nonneg q M p) (wave_tail hd hH h0 htr hm p)
    have ht := mul_le_mul_of_nonneg_right (show 32 ≤ 8*A+K*B+32 by nlinarith)
      (Real.rpow_nonneg hn.le (-(α/2)))
    rw [abs_sub_le_iff]
    constructor <;> linarith only [hu, hv, ht, wave_nonneg q N p, wave_nonneg q M p]

/-- The two analytic estimates imply uniform convergence of the full physical
quotient with a power rate. This includes the zero mode. -/
theorem strongLimit_of_fourier_resolution (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (htr : trace q = 0) (hFourier : FourierComparison (wave q)) (hreg : Resolution (wave q)) :
    ∃ G : ℝ → ℝ, StrongLimit q G := by
  obtain ⟨c, C, hc, hC, h⟩ := comparable_waves hd hH h0 htr hFourier hreg
  obtain ⟨G, A, hA, hG⟩ := weighted_dyadic_limit (F := wave q) (W := fun _ => 1)
    hc hC (fun _ => zero_le_one) (by simpa only [mul_one] using h)
  simp only [mul_one] at hG
  refine ⟨G, ?_, c, A, hc, hA, hG⟩
  have hu : TendstoUniformly (wave q) G atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    have he : Tendsto (fun N : ℝ => A * N ^ (-c)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop hc).const_mul A
    filter_upwards [hG, he.eventually (gt_mem_nhds hε)] with N hN heN p
    rw [Real.dist_eq, abs_sub_comm]
    exact (hN p).trans_lt heN
  rw [continuous_iff_continuousAt]
  intro p
  let s := {x : ℝ | |x| < |p| + 1}
  have hs : s ∈ 𝓝 p := (continuous_abs.tendsto p).eventually (gt_mem_nhds (by simp))
  suffices ContinuousOn G s from this.continuousAt hs
  apply (hu.tendstoUniformlyOn (s := s)).continuousOn
  apply Filter.Eventually.frequently
  filter_upwards [eventually_ge_atTop (|p| + 1)] with N hN
  apply (currentWave_continuous hH h0 htr N).continuousOn.congr
  intro y hy
  have hn : 1 ≤ N := by linarith [abs_nonneg p]
  have hsq : N ≤ N^2 := by nlinarith
  have hz : |y| ≤ π*N^2 := le_trans ((show |y| < |p| + 1 from hy).le.trans hN)
    (hsq.trans (le_mul_of_one_le_left (sq_nonneg N) (by linarith [pi_gt_three])))
  rw [wave, ite_eq_left hz]

end Kpz.Profile

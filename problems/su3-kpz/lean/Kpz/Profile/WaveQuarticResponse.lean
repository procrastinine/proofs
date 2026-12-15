module

public import Kpz.Profile.WaveQuarticSeries

/-!
# Extracting the fourth-order spin coefficient

We number the successive measurements by `n`, so that the radius at
index `n` is `2^(-n)` and the first measurement has radius one.
The comparison is with the physical quotient `G / (2π)`, where the
spin response is `1 - k^2 * G k`. No spatial density is assumed.
-/

@[expose] public section

noncomputable section

open Filter Real Asymptotics
open scoped Topology

namespace Kpz.Profile.Quartic

variable {A : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {α γ c C K m : ℝ}

private lemma identify {a q M : ℝ} (hG : ContinuousAt G 0) (hc : 0 < c)
    (h : ∀ x : ℝ, x ≠ 0 → |x| ≤ 1 →
      |G x / (2*π) - a - q * x^2 / 2| ≤ M * |x|^(2+c)) :
    G 0 = 2*π * a ∧
      (fun k => (1 - k^2 * G k) - (1 - G 0 * k^2 + (-π*q)*k^4)) =O[𝓝 0]
        (fun k => |k|^(4+c)) := by
  have hπ : 0 < 2*π := by positivity
  have he : G 0 / (2*π) = a := by
    have hl : ContinuousAt (fun x => |G x / (2*π) - a - q * x^2 / 2|) 0 := by fun_prop
    have hu : ContinuousAt (fun x : ℝ => M * |x|^(2+c)) 0 := by fun_prop
    have hv : ∀ᶠ x : ℝ in 𝓝[≠] 0, |G x / (2*π) - a - q * x^2 / 2| ≤ M * |x|^(2+c) := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)] with x hx hx'
      exact h x hx (by simpa only [Real.dist_eq,sub_zero] using (Metric.mem_ball.mp hx').le)
    have hw := le_of_tendsto_of_tendsto
      (hl.tendsto.mono_left nhdsWithin_le_nhds)
      (hu.tendsto.mono_left nhdsWithin_le_nhds) hv
    simpa [sub_eq_zero,Real.zero_rpow (show 2+c ≠ 0 by linarith)] using hw
  refine ⟨by rw [← he,mul_div_cancel₀ _ hπ.ne'],isBigO_iff.mpr ⟨2*π*M,?_⟩⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with k hk
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
  by_cases hz : k = 0
  · simp [hz,Real.zero_rpow (show 4+c ≠ 0 by linarith)]
  have hy : |k| ≤ 1 := by simpa only [Real.dist_eq,sub_zero] using (Metric.mem_ball.mp hk).le
  have hw := h k hz hy
  have hp : (1 - k^2 * G k) - (1 - G 0 * k^2 + (-π*q)*k^4) =
      -(2*π*k^2) * (G k / (2*π) - a - q * k^2 / 2) := by
    rw [← he]
    field_simp
    ring
  rw [hp,abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ 2*π*k^2 by positivity)]
  apply (mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*π*k^2 by positivity)).trans_eq
  rw [show 4+c = 2+(2+c) by ring,Real.rpow_add (abs_pos.mpr hz) 2 (2+c),Real.rpow_two,sq_abs]
  ring

/-- For each gain `c` below both the window gain and the geometric
threshold `1/α - 2`, the spin expansion has a remainder of order
`4+c`. In particular, `α = 0.495` permits any positive gain up to
`0.01` that is strictly below the window gain. Both series converge
absolutely. The hypotheses on the two estimates need hold only for
all sufficiently large indices. -/
theorem response_expansion
    (hG : ContinuousAt G 0) (he : ∀ n, Function.Even (A n))
    (hd : ∀ n, ContDiff ℝ 4 (A n))
    (ha : 0 < α) (hc : 0 < c) (hc' : c ≤ 2) (hg : c < γ) (hp : α*(2+c) < 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hw : ∀ᶠ n : ℕ in atTop, Window (increment A n) ((1/2:ℝ)^(n+1)) α γ C)
    (h : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, (1/2:ℝ)^n / 2 ≤ |x| → |x| ≤ 1 →
      |A n x - G x / (2*π)| ≤ K * (1/2:ℝ)^n *
        (log (2/(|x| * ((1/2:ℝ)^n)^2)))^m) :
    Summable (fun n => increment A n 0) ∧
    Summable (fun n => iteratedDeriv 2 (increment A n) 0) ∧
    G 0 = 2*π * (A 0 0 + ∑' n, increment A n 0) ∧
    let B := -π * (iteratedDeriv 2 (A 0) 0 + ∑' n, iteratedDeriv 2 (increment A n) 0)
    (fun k => (1 - k^2 * G k) - (1 - G 0 * k^2 + B*k^4)) =O[𝓝 0]
      (fun k => |k|^(4+c)) := by
  obtain ⟨b,hb,hb'⟩ := exists_between hp
  have hb₀ : 0 < b := lt_trans (by positivity) hb
  have ha' : α ≤ 1 := by nlinarith
  obtain ⟨L,hL,hl⟩ := absorb_log (J := fun x => G x / (2*π)) hK hb' h
  have hf := increment_far hL hb'.le hl
  obtain ⟨h₀,h₂,R,hr,hu⟩ := sum_window_bounds he hd ha' hC
    (by positivity : 0 ≤ 3*L) hb₀ hb'.le hc.le hc' hg hb hw hf
  obtain ⟨M,hM⟩ := quotient_remainder (he 0) (hd 0) hc.le hc'
    (fun _ hx hy => measurement_limit hb₀ hl hx hy) h₀ h₂ hr hu
  exact ⟨h₀,h₂,identify hG hc hM⟩

end Kpz.Profile.Quartic

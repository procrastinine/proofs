module

public import Kpz.Profile.WaveQuarticResolution

/-!
# Summing the changes of resolution

Outside a window the same comparison bounds the difference at its
edge. Together with the oscillation on the window this controls the
value at zero without a separate estimate there. The first finitely
many scales need only smoothness and symmetry.
-/

@[expose] public section

noncomputable section

open Filter Real Asymptotics
open scoped Topology

namespace Kpz.Profile.Quartic

variable {A : ℕ → ℝ → ℝ} {J : ℝ → ℝ} {α γ C K c b : ℝ}

lemma increment_even (he : ∀ n, Function.Even (A n)) (n : ℕ) :
    Function.Even (increment A n) := by
  intro x
  rw [increment,increment,he,he]

lemma increment_smooth (hd : ∀ n, ContDiff ℝ 4 (A n)) (n : ℕ) :
    ContDiff ℝ 4 (increment A n) := (hd _).sub (hd _)

/-- `γ` is the gain in the window estimates, while `b` is the power of
the resolution in the comparison outside the window. -/
theorem sum_window_bounds (he : ∀ n, Function.Even (A n)) (hd : ∀ n, ContDiff ℝ 4 (A n))
    (ha : α ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hb : 0 < b) (hb' : b ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 2)
    (hg : c < γ) (hp : α*(2+c) < b)
    (hw : ∀ᶠ n : ℕ in atTop, Window (increment A n) ((1/2:ℝ)^(n+1)) α γ C)
    (hf : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, (1/2:ℝ)^(n+1) ≤ |x| → |x| ≤ 1 →
      |increment A n x| ≤ K * ((1/2:ℝ)^(n+1))^b) :
    Summable (fun n => increment A n 0) ∧
    Summable (fun n => iteratedDeriv 2 (increment A n) 0) ∧
    ∃ R : ℕ → ℝ, Summable R ∧ ∀ n, ∀ x : ℝ, |x| ≤ 1 →
      |increment A n x - increment A n 0 - iteratedDeriv 2 (increment A n) 0 * x^2 / 2| ≤
        R n * |x|^(2+c) := by
  have hg' : 0 < γ := hc.trans_lt hg
  constructor
  · apply ((summable_succ_scales hb).mul_left (K + 5*C)).of_norm_bounded_eventually_nat
    filter_upwards [hw,hf] with n hn hf'
    have hr := resolution_pos (n+1)
    have hr' := resolution_le (n+1)
    rw [Real.norm_eq_abs]
    exact hn.center hr hr' ha hC (by linarith : b ≤ 2+γ)
      (hf' _ (by rw [abs_of_pos hr]) (by rwa [abs_of_pos hr]))
  constructor
  · apply ((summable_succ_scales hg').mul_left (12*C)).of_norm_bounded_eventually_nat
    filter_upwards [hw] with n hn
    rw [Real.norm_eq_abs]
    exact hn.second (resolution_pos _) (resolution_le _) ha hC
      (increment_even he n) (increment_smooth hd n)
  let U (n : ℕ) := 11*C * ((1/2:ℝ)^(n+1))^(γ-c) +
    (2*K + 5*C) * ((1/2:ℝ)^(n+1))^(b-α*(2+c))
  have hu : Summable U :=
    ((summable_succ_scales (sub_pos.mpr hg)).mul_left (11*C)).add
      ((summable_succ_scales (sub_pos.mpr hp)).mul_left (2*K + 5*C))
  choose V _ hv using fun n => bounded_taylor (increment_even he n)
    (increment_smooth hd n) hc hc'
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hw.and hf)
  refine ⟨fun n => if N ≤ n then U n else V n,?_,fun n x hx => ?_⟩
  · apply hu.congr_atTop
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [ite_eq_left hn]
  · dsimp only
    split
    next hn =>
      exact (hN n hn).1.remainder (resolution_pos _) (resolution_le _) ha hC hK
        (increment_even he n) (increment_smooth hd n) (by linarith : b ≤ 2+γ)
        hc hc' (hN n hn).2 x hx
    next => exact hv n x hx

private lemma sum_remainder (x : ℝ) (hj : Tendsto (fun n => A n x) atTop (𝓝 (J x)))
    (h₀ : Summable (fun n => increment A n 0))
    (h₂ : Summable (fun n => iteratedDeriv 2 (increment A n) 0))
    {R : ℕ → ℝ} (hr : Summable R)
    (hb : ∀ n, |increment A n x - increment A n 0 -
        iteratedDeriv 2 (increment A n) 0 * x^2 / 2| ≤ R n * |x|^(2+c)) :
    |J x - A 0 x - (∑' n, increment A n 0) -
      (∑' n, iteratedDeriv 2 (increment A n) 0) * x^2 / 2| ≤
        (∑' n, R n) * |x|^(2+c) := by
  let P (n : ℕ) := increment A n x - increment A n 0 -
    iteratedDeriv 2 (increment A n) 0 * x^2 / 2
  have hh := hr.mul_right (|x|^(2+c))
  have h (n : ℕ) : ‖P n‖ ≤ R n * |x|^(2+c) := by rw [Real.norm_eq_abs]; exact hb n
  have hs : Summable P := Summable.of_norm_bounded hh h
  have ht := ((hj.sub_const (A 0 x)).sub h₀.hasSum.tendsto_sum_nat).sub
    ((h₂.hasSum.tendsto_sum_nat.mul_const (x^2)).div_const 2)
  have he : (∑' n, P n) = J x - A 0 x - (∑' n, increment A n 0) -
      (∑' n, iteratedDeriv 2 (increment A n) 0) * x^2 / 2 := by
    apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
    apply ht.congr'
    filter_upwards with N
    simp only [P,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_div]
    rw [show ∑ n ∈ Finset.range N, increment A n x = A N x - A 0 x from
      Finset.sum_range_sub (fun n => A n x) N]
  rw [← he,← Real.norm_eq_abs,← tsum_mul_right]
  exact tsum_of_norm_bounded hh.hasSum h

/-- Summing the expansion terms gives the physical quotient throughout
a punctured neighborhood of zero. -/
theorem quotient_remainder (he : Function.Even (A 0)) (hd : ContDiff ℝ 4 (A 0))
    (hc : 0 ≤ c) (hc' : c ≤ 2)
    (hj : ∀ x : ℝ, x ≠ 0 → |x| ≤ 1 → Tendsto (fun n => A n x) atTop (𝓝 (J x)))
    (h₀ : Summable (fun n => increment A n 0))
    (h₂ : Summable (fun n => iteratedDeriv 2 (increment A n) 0))
    {R : ℕ → ℝ} (hr : Summable R)
    (hb : ∀ n, ∀ x : ℝ, |x| ≤ 1 →
      |increment A n x - increment A n 0 - iteratedDeriv 2 (increment A n) 0 * x^2 / 2| ≤
        R n * |x|^(2+c)) :
    ∃ M : ℝ, ∀ x : ℝ, x ≠ 0 → |x| ≤ 1 →
      |J x - (A 0 0 + ∑' n, increment A n 0) -
        (iteratedDeriv 2 (A 0) 0 + ∑' n, iteratedDeriv 2 (increment A n) 0) * x^2 / 2| ≤
          M * |x|^(2+c) := by
  obtain ⟨B,_,hB⟩ := bounded_taylor he hd hc hc'
  refine ⟨B + ∑' n, R n, fun x hx hy => ?_⟩
  have hv := sum_remainder x (hj x hx hy) h₀ h₂ hr (fun n => hb n x hy)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hB x hy),abs_le.mp hv]

end Kpz.Profile.Quartic

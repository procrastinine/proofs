import Kpz.ModeExclusion.SmearedBessel
import Kpz.ModeExclusion.BlockKernel
import Kpz.Profile.ScatterGaugeDecay

/-!
# Decorrelation of spin-block squares from Fourier decay

Only vanishing of the response at positive infinity is needed. A
spatial density of one sign or a pointwise spatial limit is unnecessary.
-/

noncomputable section
open Real MeasureTheory Filter Finset Topology Kpz.Transport Kpz.Profile
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock

namespace Kpz.ModeExclusion.Microscopic


open Matrix
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

lemma momentum_vanish (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hdec : Tendsto (response G) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => cosineIncrement (fun p => (response G (p*t^(2/3:ℝ)))^2) 1)
      atTop (𝓝 0) := by
  have hr := hg.response_bounds hd hh h0 ht
  have hn : ∀ᵐ p : ℝ, Tendsto (fun t : ℝ => (response G (p*t^(2/3:ℝ)))^2) atTop
      (𝓝 (0:ℝ)) := by
    filter_upwards [volume.ae_ne (0:ℝ)] with p hp
    have hx := (tendsto_rpow_atTop (by norm_num : 0 < (2/3:ℝ))).const_mul_atTop
      (abs_pos.mpr hp)
    have he := (hdec.comp hx).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at he
    refine he.congr' (.of_forall fun t => ?_)
    simp only [Function.comp_apply]
    rcases le_total 0 p with h'|h'
    · rw [abs_of_nonneg h']
    rw [abs_of_nonpos h',neg_mul,hg.response_even hd hh h0 ht]
  have hm (t : ℝ) : Measurable (fun p => (response G (p*t^(2/3:ℝ)))^2) :=
    ((hg.response_continuous.comp (continuous_id.mul continuous_const)).pow 2).measurable
  have hb (t p : ℝ) : |(response G (p*t^(2/3:ℝ)))^2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hr _)
  simpa only [cosineIncrement,mul_zero,integral_zero] using
    (cosineIncrement_tendsto (M:=fun t p => (response G (p*t^(2/3:ℝ)))^2)
      (R:=fun _ => 0) (.of_forall hm) (.of_forall hb) hn 1)

theorem smeared_decay (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hdec : Tendsto (response G) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop, ∀ M : ℕ,
      (M:ℝ)⁻¹ * ∑ i ∈ range M, ∑ j ∈ range M, (smeared G t i j)^2 ≤ ε := by
  intro ε hε
  have hv := (momentum_vanish hg hd hh h0 ht hdec).comp tendsto_natCast_atTop_atTop
  filter_upwards [hv.eventually (gt_mem_nhds hε)] with t ht' M
  rcases Nat.eq_zero_or_pos M with rfl|hM
  · simp [hε.le]
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  rw [inv_mul_le_iff₀ hm]
  let R (p : ℝ) := response G (p*(t:ℝ)^(2/3:ℝ))
  have hr : Measurable R := (hg.response_continuous.comp
    (continuous_id.mul continuous_const)).measurable
  have hb : ∀ p, |R p| ≤ 1 := fun p => hg.response_bounds hd hh h0 ht _
  calc
    _ ≤ ∑ _i ∈ range M, ε := by
      apply sum_le_sum
      intro i _
      have he := cosine_bessel hr hb (range M) i
      simp only [unit_kernel] at he
      exact he.trans ht'.le
    _ = _ := by simp [nsmul_eq_mul]

lemma vanishes_of_moving (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hf : Gauge.Moving G) :
    Tendsto (response G) atTop (𝓝 0) := by
  obtain ⟨A,_,hA⟩ := hf.decay hg hd hh h0 ht (show 0 < (1:ℝ) by norm_num)
  have he : Tendsto (fun p : ℝ => A*p⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul A
  apply squeeze_zero_norm' _ he
  filter_upwards [eventually_ge_atTop (1:ℝ)] with p hp
  simpa only [Real.norm_eq_abs,show (-2+1:ℝ) = -1 by norm_num,Real.rpow_neg_one] using hA p hp

end Kpz.ModeExclusion.Microscopic


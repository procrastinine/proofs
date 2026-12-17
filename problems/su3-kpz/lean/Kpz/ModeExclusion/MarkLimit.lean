import Kpz.ModeExclusion.MarkPulse
import Kpz.ModeExclusion.ExchangeSum

/-!
# Passage from the rectangular spin to the static exchange constants

No convergence hypothesis on the random fields is needed. The limits
hold for every choice of a positive, possibly diverging, block count.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical
open Kpz.Profile.Cut.Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)


lemma scaled_variance (d a : ℕ) [NeZero d] :
    Tendsto (fun N : ℕ => rowVariance d a (2*N-a)/(N:ℝ)^2) atTop
      (𝓝 (4*varianceRatio d a)) := by
  have ht : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have h₁ := (ht.const_mul (a:ℝ)).const_sub 2
  have h₂ := (ht.const_mul (d:ℝ)).add h₁
  have h := (h₁.const_mul (varianceRatio d a)).mul h₂
  simp only [mul_zero,sub_zero,zero_add] at h
  rw [show varianceRatio d a * 2 * 2 = 4 * varianceRatio d a by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop a] with N hN
  rw [rowVariance_factor,Nat.cast_sub (by omega)]
  push_cast
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  field_simp

lemma unit_decay :
    Tendsto (fun N : ℕ => (1-1/(N:ℝ)^2)^(N^2)) atTop (𝓝 ((Real.exp 1)⁻¹)) := by
  have h : Tendsto (fun N : ℕ => N^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  simpa [Function.comp_def,Real.exp_neg,sub_eq_add_neg,neg_div] using
    (Real.tendsto_one_add_div_pow_exp (-1)).comp h

theorem witness_norm_limit (M : ℕ → ℕ) (hM : ∀ᶠ N in atTop, 1 ≤ M N) :
    Tendsto (fun N => ‖witness hS ha₁ ha N (M N)‖^2) atTop (𝓝 (exchangeSigma d a ^ 2)) := by
  have ht := (scaled_variance d a).const_mul (((d:ℝ)^2 - 1) / (4*d^2))
  have e : ((d:ℝ)^2-1)/(4*d^2) * (4*varianceRatio d a) = exchangeSigma d a ^ 2 := by
    have hd : 1 < (d:ℝ) := by exact_mod_cast ha₁.trans_lt ha
    have hs : 0 < (d:ℝ)^2-1 := by nlinarith
    have had : 0 < (d:ℝ)-a := sub_pos.mpr (by exact_mod_cast ha)
    rw [exchangeSigma,div_pow,Real.sq_sqrt (by positivity),varianceRatio]
    field_simp
  rw [e] at ht
  apply ht.congr'
  filter_upwards [hM,eventually_gt_atTop a] with N hM' hN
  rw [witness_norm hS ha₁ ha (by omega) hM']

theorem probe_witness_limit (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    (M : ℕ → ℕ) (hM : ∀ᶠ N in atTop, 1 ≤ M N) :
    Tendsto (fun N => (⟪probe q N (M N),witness hS ha₁ ha N (M N)⟫_ℂ).re)
      atTop (𝓝 (exchangeOverlap d a 1 0 1)) := by
  have h := ((scaled_variance d a).const_mul (1/(d:ℝ))).mul unit_decay
  rw [exchangeOverlap_unit]
  have e : (1/(d:ℝ)) * (4*varianceRatio d a) = 4*((a:ℝ)*(d-a))/(d*(d^2-1)) := by
    unfold varianceRatio
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [e] at h
  apply h.congr'
  filter_upwards [hM,eventually_gt_atTop a] with N hM' hN
  rw [probe_witness hS ha₁ ha hh ht (by omega) hM', Complex.ofReal_re,hn]

end Kpz.ModeExclusion.Microscopic

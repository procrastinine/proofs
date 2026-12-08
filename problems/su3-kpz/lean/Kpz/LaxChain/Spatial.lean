import Kpz.LaxChain.Transfer
import Kpz.Transport.MomentsKernel

/-!
# thm:spatial for a Lax family

As `Kpz/Transport/MomentsKernel.lean` and `Kpz/Transport/MomentsSpatial.lean`, for `LChain`
(thm:lax-family): lem:Xp-formula for `0 < p < 2` and the two-sided bound
`l t^{2p/3} e^{-BΦ(log t)} ≤ X_p(t) ≤ u t^{2p/3} e^{BΦ(log t)}`, `X_p(t) = Σ_x |x|^p c_t(x)`, with
one loss constant `B` for all `p`. The kernels and the normalizer `a_p` are those of
`Kpz/Transport/MomentsKernel.lean`.
-/

noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology
open Kpz.Transport (weight momentNormalizer kernelMajorant weight_nonneg momentNormalizer_pos
  kernelMajorant_integrable fractionalKernel_dilate)

namespace Kpz.LaxChain

variable {c : LConsts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `X_p(t) = Σ_x |x|^p c_t(x)` (before lem:Xp-formula). -/
def spatialMoment (X : LChain c H) (p t : ℝ) := ∑' x : ℤ, |(x:ℝ)| ^ p * X.ct t x

theorem summable_spatialMoment (X : LChain c H) {p : ℝ} (hp : 0 < p) (hp2 : p < 2) (t : ℝ) :
    Summable (fun x : ℤ => |(x:ℝ)| ^ p * |X.ct t x|) := by
  apply Summable.of_nonneg_of_le (fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)) _ (X.ct_summable t)
  intro x
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rcases le_total |(x:ℝ)| 1 with h | h
  · have := Real.rpow_le_one (abs_nonneg (x:ℝ)) h hp.le
    nlinarith [sq_nonneg (x:ℝ)]
  · have := Real.rpow_le_rpow_of_exponent_le h hp2.le
    rw [Real.rpow_two, sq_abs] at this
    linarith

/-- lem:Xp-formula: `a_p X_p(t) = ∫_0^∞ (1 - C(k,t)) k^{-1-p} dk`. -/
theorem spatialMoment_formula (X : LChain c H) {p : ℝ} (hp : 0 < p) (hp2 : p < 2) (t : ℝ) :
    momentNormalizer p * spatialMoment X p t =
      ∫ k in Ioi 0, (1-Ckt X k t) * weight p k := by
  simp_rw [one_sub_Ckt, ← tsum_mul_right, mul_assoc]
  let f (x : ℤ) (k : ℝ) := X.ct t x * ((1 - Real.cos (k*x)) * weight p k)
  have hi (x : ℤ) : IntegrableOn (f x) (Ioi 0) := (fractionalKernel_dilate hp hp2 x).1.const_mul _
  have hn (x : ℤ) : ∫ k in Ioi 0, ‖f x k‖ = |X.ct t x| * (|(x:ℝ)| ^ p * momentNormalizer p) := by
    have he (k : ℝ) : ‖f x k‖ = |X.ct t x| * ((1 - Real.cos (k*x)) * weight p k) := by
      unfold f
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (weight_nonneg _ _))]
    simp_rw [he]
    rw [integral_const_mul, (fractionalKernel_dilate hp hp2 x).2]
  have hs : Summable fun x : ℤ => ∫ k in Ioi 0, ‖f x k‖ :=
    ((summable_spatialMoment X hp hp2 t).mul_right (momentNormalizer p)).congr (fun x => by rw [hn]; ring)
  change _ = ∫ k in Ioi 0, ∑' x : ℤ, f x k
  rw [← integral_tsum_of_summable_integral_norm hi hs, spatialMoment, ← tsum_mul_left]
  congr 1
  funext x
  simp only [f, integral_const_mul, (fractionalKernel_dilate hp hp2 x).2]
  ring


private theorem majorant_scale {a : ℝ} (ha : 0 < a) (p k : ℝ) :
    a ^ (1+p) * kernelMajorant p (a*k) = min ((a*k)^2) 2 * weight p k := by
  simp only [kernelMajorant, weight, abs_mul, abs_of_pos ha, Real.mul_rpow ha.le (abs_nonneg k)]
  have h : a ^ (1+p) * a ^ (-1-p) = 1 := by
    rw [← Real.rpow_add ha, show 1+p+(-1-p) = 0 by ring, Real.rpow_zero]
  linear_combination min ((a*k)^2) 2 * |k| ^ (-1-p) * h

private theorem spatial_upper_aux {p a C : ℝ} (hp : 0 < p) (hp2 : p < 2) (ha : 0 < a)
    (hC : 1 ≤ C) {f : ℝ → ℝ} (hm : Measurable f) (hn : ∀ k, 0 ≤ f k)
    (hlo : ∀ k, f k ≤ C * (a*k)^2) (hhi : ∀ k, f k ≤ 2) :
    IntegrableOn (fun k => f k * weight p k) (Ioi 0) ∧
    (∫ k in Ioi 0, f k * weight p k) ≤ C * (∫ k in Ioi 0, kernelMajorant p k) * a^p := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hi := ((integrableOn_Ioi_comp_mul_left_iff (kernelMajorant p) 0 ha).mpr
      (by simpa using kernelMajorant_integrable hp hp2)).const_mul (C * a^(1+p))
  have hb (k : ℝ) : f k * weight p k ≤ C * a^(1+p) * kernelMajorant p (a*k) := by
    rw [mul_assoc, majorant_scale ha, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _)
    rw [mul_min_of_nonneg _ _ hC0]
    exact le_min (hlo k) ((hhi k).trans (by linarith))
  have hi' : IntegrableOn (fun k => f k * weight p k) (Ioi 0) := by
    apply hi.mono' (by unfold weight; fun_prop)
    exact ae_of_all _ fun k => by rw [Real.norm_of_nonneg (mul_nonneg (hn k) (weight_nonneg _ _))]; exact hb k
  refine ⟨hi', (integral_mono hi' hi hb).trans_eq ?_⟩
  rw [integral_const_mul, integral_comp_mul_left_Ioi _ _ ha, mul_zero, smul_eq_mul,
    show 1+p=p+1 by ring, Real.rpow_add_one ha.ne' p]
  field_simp

private theorem spatial_lower_aux {p κ b : ℝ} (hp2 : p < 2) (hκ : 0 < κ) (hb : 0 ≤ b)
    {f : ℝ → ℝ} (hint : IntegrableOn (fun k => f k * weight p k) (Ioi 0))
    (h0 : ∀ k, 0 ≤ f k) (hlow : ∀ k, κ ≤ k → k ≤ 2*κ → b*k^3 ≤ f k) :
    b * κ ^ (3-p) ≤ ∫ k in Ioi 0, f k * weight p k := by
  have hsub : Ioc κ (2 * κ) ⊆ Ioi 0 := fun _ hk => hκ.trans hk.1
  calc b * κ ^ (3-p) = ∫ _ in Ioc κ (2*κ), b * κ ^ (2-p) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
          show 3-p = (2-p)+1 by ring, Real.rpow_add_one hκ.ne']; ring
    _ ≤ ∫ k in Ioc κ (2*κ), f k * weight p k := by
        apply setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub) measurableSet_Ioc
        intro k hk
        have hk0 := hκ.trans hk.1
        calc b * κ^(2-p) ≤ b * k^(2-p) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hκ.le hk.1.le (sub_nonneg.mpr hp2.le)) hb
          _ = b * k^3 * weight p k := by
            rw [weight, abs_of_pos hk0, mul_assoc, ← Real.rpow_natCast k 3, ← Real.rpow_add hk0]
            congr 2; norm_num; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hlow k hk.1.le hk.2) (weight_nonneg _ _)
    _ ≤ _ := setIntegral_mono_set hint (ae_of_all _ fun k => mul_nonneg (h0 k) (weight_nonneg _ _))
      (ae_of_all _ fun _ hy => hsub hy)

/-- **thm:spatial** for a Lax family, with one loss constant `B` for all
`0 < p < 2`. -/
theorem spatial_bounds (c : LConsts) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ, 0 < p → p < 2 →
      ∃ l u t₀ : ℝ, 0 < l ∧ l ≤ u ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (X : LChain c H) (t : ℝ), t₀ ≤ t →
        l*t^(2*p/3)*exp (-B*Phi (log t)) ≤ spatialMoment X p t ∧
        spatialMoment X p t ≤ u*t^(2*p/3)*exp (B*Phi (log t)) := by
  obtain ⟨C, hC, hdep⟩ := departure_upper c
  obtain ⟨A, τ₀, hA, hlow⟩ := departure_lower c
  let B := max C (2*A)
  have hBC : C ≤ B := le_max_left _ _
  have hBA : 2*A ≤ B := le_max_right _ _
  refine ⟨B, hC.trans hBC, ?_⟩
  intro p hp hp2
  let b := (43/384:ℝ) * c.bL^2 * (2/π)^3
  have hb : 0 < b := by dsimp [b]; have := pi_pos; have := c.bL_pos; positivity
  let l := b / (2:ℝ)^(3-p) / momentNormalizer p
  let u := (C+1) * (∫ k in Ioi 0, kernelMajorant p k) / momentNormalizer p
  have hap := momentNormalizer_pos hp hp2
  have hl : 0 < l := by dsimp [l]; positivity
  have hu : 0 ≤ u := by
    apply div_nonneg _ hap.le
    exact mul_nonneg (by linarith) (setIntegral_nonneg measurableSet_Ioi (fun k _ =>
      mul_nonneg (le_min (sq_nonneg k) (by norm_num)) (weight_nonneg p k)))
  refine ⟨l, max l u, exp (max 1 τ₀), hl, le_max_left _ _, ?_⟩
  intro H _ _ _ X t ht
  have ht0 := (exp_pos _).trans_le ht
  let τ := log t
  have hτ : max 1 τ₀ ≤ τ := by simpa [τ, log_exp] using Real.log_le_log (exp_pos _) ht
  have hτ1 : 1 ≤ τ := (le_max_left _ _).trans hτ
  have hτl : τ₀ ≤ τ := (le_max_right _ _).trans hτ
  have he : exp τ = t := exp_log ht0
  have hΦ := Phi_nonneg τ
  let a := exp (2/3*τ + C/2*Phi τ)
  have ha : 0 < a := exp_pos _
  have hsq (k : ℝ) : 1 - Ckt X k t ≤ (C+1)*(a*k)^2 := by
    rw [one_sub_Ckt_eq, ← he]
    refine (hdep H X k τ hτ1).trans ?_
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Dk_sq_le k) hC)
      (exp_pos (4/3*τ + C*Phi τ)).le
    have hexp : a^2 = exp (4/3*τ+C*Phi τ) := by dsimp [a]; rw [sq, ← exp_add]; congr 1; ring
    rw [mul_pow, hexp]
    nlinarith [mul_nonneg (sq_nonneg k) (exp_pos (4/3*τ+C*Phi τ)).le]
  obtain ⟨hi,hU⟩ := spatial_upper_aux (f := fun k => 1-Ckt X k t) hp hp2 ha (show 1 ≤ C+1 by linarith)
    ((continuous_const.sub (continuous_Ckt X t)).measurable) (fun k => one_sub_Ckt_nonneg X k t)
    hsq (fun k => one_sub_Ckt_le_two X k t)
  let κ := kap A τ
  have hκ : 0 < κ := by dsimp [κ, kap]; positivity
  have hκ1 : 2*κ ≤ 1 := by
    dsimp [κ, kap]
    have := exp_le_one_iff.mpr (show -(2/3)*τ-2/3*A*Phi τ ≤ 0 by nlinarith [mul_nonneg hA hΦ])
    linarith
  have hlk (k : ℝ) (hk : κ ≤ k) (hk' : k ≤ 2*κ) :
      (b*exp (2*τ))*k^3 ≤ 1 - Ckt X k t := by
    rw [one_sub_Ckt_eq, ← he]
    refine le_trans ?_ (hlow H X τ hτl k hk hk')
    have hj := Dk_ge_jordan (hκ.le.trans hk) (show k ≤ π by linarith [pi_gt_three])
    have hj3 := pow_le_pow_left₀ (show 0 ≤ 2/π*k by have := pi_pos; have := hκ.le.trans hk; positivity) hj 3
    dsimp [b]
    calc _ = (43/384 * c.bL^2 * exp (2*τ)) * (2/π*k)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hj3 (by positivity)
  have hL := spatial_lower_aux hp2 hκ (mul_pos hb (exp_pos _)).le hi
    (fun k => one_sub_Ckt_nonneg X k t) hlk
  rw [← spatialMoment_formula X hp hp2 t] at hL hU
  have htp : t^(2*p/3) = exp (τ*(2*p/3)) := Real.rpow_def_of_pos ht0 _
  constructor
  · have heL : exp (2*τ)*κ^(3-p) =
        exp (τ*(2*p/3) - (2/3*(3-p)*A)*Phi τ) / (2:ℝ)^(3-p) := by
      dsimp [κ, kap]
      rw [Real.div_rpow (exp_pos _).le (by norm_num), ← Real.exp_mul, ← mul_div_assoc, ← exp_add]
      congr 2; ring
    have hcore : b/(2:ℝ)^(3-p)*exp (τ*(2*p/3)-B*Phi τ) ≤ momentNormalizer p * spatialMoment X p t := by
      rw [mul_assoc, heL] at hL
      have hE : exp (τ*(2*p/3)-B*Phi τ) ≤ exp (τ*(2*p/3)-(2/3*(3-p)*A)*Phi τ) := by
        apply exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right (show 2/3*(3-p)*A ≤ B by nlinarith [mul_nonneg hp.le hA]) hΦ
        linarith
      calc _ ≤ b/(2:ℝ)^(3-p)*exp (τ*(2*p/3)-(2/3*(3-p)*A)*Phi τ) := by gcongr
        _ ≤ _ := by convert hL using 1; ring_nf
    rw [htp, mul_assoc, ← exp_add]
    change l * exp (τ*(2*p/3)+ -B*Phi τ) ≤ _
    dsimp [l]
    rw [div_mul_eq_mul_div, div_le_iff₀ hap]
    convert hcore using 1 <;> ring_nf
  · have haE : a^p ≤ exp (τ*(2*p/3) + B*Phi τ) := by
      dsimp [a]
      rw [← Real.exp_mul, exp_le_exp]
      have := mul_le_mul_of_nonneg_right (show p*(C/2) ≤ B by nlinarith [mul_nonneg (sub_nonneg.mpr hp2.le) hC]) hΦ
      linarith
    have hX : spatialMoment X p t ≤ u * a^p := by
      dsimp [u]
      rw [div_mul_eq_mul_div, le_div_iff₀ hap]
      simpa [mul_comm (spatialMoment X p t)] using hU
    rw [htp, mul_assoc, ← exp_add]
    exact hX.trans (mul_le_mul (le_max_right l u) haE (Real.rpow_nonneg ha.le _) (hu.trans (le_max_right _ _)))
end Kpz.LaxChain

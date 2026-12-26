import Mathlib

/-!
# Difference quotients of random smooth functions

For a smooth function the `n`-th forward difference quotient with step `h`
is an average of the `n`-th derivative over a box of side `h`. For a
family of smooth functions indexed by a measure space this gives a bound,
in mean, of the difference between the quotient and the derivative by
`n h S`, where `S` bounds the mean of the next derivative.
-/

noncomputable section

open MeasureTheory Set fwdDiff
open scoped ENNReal ContDiff

namespace Kpz.ThermalPressure.Difference

variable {h : ℝ}

lemma iter_shift (g : ℝ → ℝ) (n : ℕ) (x s : ℝ) :
    (fwdDiff h)^[n] (fun y => g (y + s)) x = (fwdDiff h)^[n] g (x + s) := by
  rw [fwdDiff_iter_eq_sum_shift,fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  ring

lemma iter_integral (n : ℕ) (G : ℝ → ℝ → ℝ) (x : ℝ)
    (hG : ∀ y, IntervalIntegrable (G y) volume 0 h) :
    (fwdDiff h)^[n] (fun y => ∫ s in (0:ℝ)..h, G y s) x =
      ∫ s in (0:ℝ)..h, (fwdDiff h)^[n] (fun y => G y s) x := by
  simp only [fwdDiff_iter_eq_sum_shift,zsmul_eq_mul]
  rw [intervalIntegral.integral_finsetSum (f := fun k s =>
    ((((-1 : ℤ)^(n-k) * n.choose k : ℤ) : ℝ)) * G (x + k • h) s)
    (fun k _ => (hG _).const_mul _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul]

lemma diff_eq (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (y : ℝ) :
    Δ_[h] g y = ∫ s in (0:ℝ)..h, deriv g (y + s) := by
  rw [intervalIntegral.integral_comp_add_left (deriv g) y,add_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ =>
      (hg.differentiable one_ne_zero z).hasDerivAt)
    ((hg.continuous_deriv le_rfl).intervalIntegrable _ _),fwdDiff]

lemma iter_succ (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : ℝ) :
    (fwdDiff h)^[n+1] g x = ∫ s in (0:ℝ)..h, (fwdDiff h)^[n] (deriv g) (x + s) := by
  have h₁ : Δ_[h] g = fun y => ∫ s in (0:ℝ)..h, deriv g (y + s) :=
    funext fun y => diff_eq g (hg.of_le (by norm_cast)) y
  rw [Function.iterate_succ_apply,h₁,iter_integral]
  · simp_rw [iter_shift (deriv g) n x]
  · intro y
    exact ((hg.continuous_deriv (by norm_cast)).comp (continuous_const.add continuous_id)).intervalIntegrable _ _

/-- The error of the `n`-th difference quotient. -/
def err (h : ℝ) (n : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (h^n)⁻¹ * (fwdDiff h)^[n] g x - iteratedDeriv n g x

lemma err_zero (g : ℝ → ℝ) (x : ℝ) : err h 0 g x = 0 := by
  simp [err]

lemma err_continuous (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℕ) : Continuous (err h n g) := by
  have hc : Continuous ((fwdDiff h)^[n] g) := by
    have : (fwdDiff h)^[n] g = fun y => ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ (n - k) * n.choose k) • g (y + k • h) :=
      funext fun y => fwdDiff_iter_eq_sum_shift h g n y
    rw [this]
    exact continuous_finsetSum _ fun k _ =>
      ((hg.continuous.comp (continuous_id.add continuous_const)).const_smul
        ((-1 : ℤ) ^ (n - k) * n.choose k) :)
  exact (continuous_const.mul hc).sub (hg.continuous_iteratedDeriv n (by exact_mod_cast le_top))

lemma err_succ (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hh : 0 < h) (n : ℕ) (x : ℝ) :
    err h (n+1) g x = h⁻¹ * (∫ s in (0:ℝ)..h, err h n (deriv g) (x + s)) +
      h⁻¹ * ∫ s in (0:ℝ)..h, (iteratedDeriv (n+1) g (x + s) - iteratedDeriv (n+1) g x) := by
  have hd : ContDiff ℝ ∞ (deriv g) := by simpa using hg.iterate_deriv 1
  have hi₁ : IntervalIntegrable (fun s => err h n (deriv g) (x + s)) volume 0 h :=
    ((err_continuous _ hd n).comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hc : Continuous (iteratedDeriv (n+1) g) := hg.continuous_iteratedDeriv _ (by exact_mod_cast le_top)
  have hi₂ : IntervalIntegrable (fun s => iteratedDeriv (n+1) g (x + s)) volume 0 h :=
    (hc.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have he (s : ℝ) : (fwdDiff h)^[n] (deriv g) (x + s) =
      h^n * (err h n (deriv g) (x + s) + iteratedDeriv (n+1) g (x + s)) := by
    rw [err,iteratedDeriv_succ',mul_add,mul_sub,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hh.ne'),
      one_mul]
    ring
  have h₁ : ∫ s in (0:ℝ)..h, (fwdDiff h)^[n] (deriv g) (x + s) =
      h^n * ((∫ s in (0:ℝ)..h, err h n (deriv g) (x + s)) +
        ∫ s in (0:ℝ)..h, iteratedDeriv (n+1) g (x + s)) := by
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi₁ hi₂]
  rw [intervalIntegral.integral_sub hi₂ intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero]
  change (h^(n+1))⁻¹ * (fwdDiff h)^[n+1] g x - iteratedDeriv (n+1) g x = _
  rw [iter_succ g hg,h₁,pow_succ,mul_inv]
  have hn : (h^n)⁻¹ * h⁻¹ * (h^n * ((∫ s in (0:ℝ)..h, err h n (deriv g) (x + s)) +
      ∫ s in (0:ℝ)..h, iteratedDeriv (n+1) g (x + s))) = h⁻¹ * ((∫ s in (0:ℝ)..h,
        err h n (deriv g) (x + s)) + ∫ s in (0:ℝ)..h, iteratedDeriv (n+1) g (x + s)) := by
    field_simp
  rw [hn,mul_add,mul_sub,← mul_assoc h⁻¹ h,inv_mul_cancel₀ hh.ne',one_mul]
  ring

/-- The increment of a function over `[x, x+s]` is bounded by the integral of its derivative
over `[x, x+a]` when `0 ≤ s ≤ a`. -/
lemma shift_le (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (x : ℝ) {s a : ℝ} (hs : 0 ≤ s) (ha : s ≤ a) :
    ‖g (x + s) - g x‖ₑ ≤ ∫⁻ τ in Ioc 0 a, ‖deriv g (x + τ)‖ₑ := by
  have h₁ : g (x + s) - g x = ∫ τ in (0:ℝ)..s, deriv g (x + τ) := by
    rw [intervalIntegral.integral_comp_add_left (deriv g) x,add_zero,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ =>
        (hg.differentiable one_ne_zero z).hasDerivAt)
      ((hg.continuous_deriv le_rfl).intervalIntegrable _ _)]
  rw [h₁,intervalIntegral.integral_of_le hs]
  exact (enorm_integral_le_lintegral_enorm _).trans
    (lintegral_mono_set (Ioc_subset_Ioc_right ha))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]

lemma lintegral_Ioc_le {a S : ℝ} (ha : 0 ≤ a) {G : ℝ → ℝ≥0∞} (hG : ∀ τ ∈ Ioc 0 a, G τ ≤ ENNReal.ofReal S) :
    ∫⁻ τ in Ioc 0 a, G τ ≤ ENNReal.ofReal (a * S) := by
  calc ∫⁻ τ in Ioc 0 a, G τ ≤ ∫⁻ τ in Ioc 0 a, ENNReal.ofReal S := setLIntegral_mono measurable_const hG
    _ = ENNReal.ofReal a * ENNReal.ofReal S := by
        rw [setLIntegral_const,Real.volume_Ioc,sub_zero,mul_comm]
    _ = ENNReal.ofReal (a * S) := (ENNReal.ofReal_mul ha).symm

/-- In mean, the increment over `[x, x+a]` is at most `a S` when `S` bounds the mean of the
derivative there. -/
theorem shift_moment (f : Ω → ℝ → ℝ) (hf : ∀ w, ContDiff ℝ 1 (f w))
    (hm : Measurable (fun p : Ω × ℝ => deriv (f p.1) p.2)) {x a S : ℝ} (ha : 0 ≤ a)
    (hS : ∀ τ ∈ Icc x (x + a), ∫⁻ w, ‖deriv (f w) τ‖ₑ ∂μ ≤ ENNReal.ofReal S) {s : ℝ}
    (hs : 0 ≤ s) (hsa : s ≤ a) :
    ∫⁻ w, ‖f w (x + s) - f w x‖ₑ ∂μ ≤ ENNReal.ofReal (a * S) := by
  calc ∫⁻ w, ‖f w (x + s) - f w x‖ₑ ∂μ
      ≤ ∫⁻ w, (∫⁻ τ in Ioc 0 a, ‖deriv (f w) (x + τ)‖ₑ) ∂μ :=
        lintegral_mono fun w => shift_le (f w) (hf w) x hs hsa
    _ = ∫⁻ τ in Ioc 0 a, (∫⁻ w, ‖deriv (f w) (x + τ)‖ₑ ∂μ) := by
        refine lintegral_lintegral_swap ?_
        exact ((hm.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))).enorm).aemeasurable
    _ ≤ ENNReal.ofReal (a * S) := by
        refine lintegral_Ioc_le ha fun τ hτ => hS _ ⟨by linarith [hτ.1],by linarith [hτ.2]⟩

lemma err_measurable (f : Ω → ℝ → ℝ) (hm : ∀ m, Measurable (fun p : Ω × ℝ => iteratedDeriv m (f p.1) p.2))
    (n : ℕ) : Measurable (fun p : Ω × ℝ => err h n (f p.1) p.2) := by
  have h₀ := hm 0
  simp only [iteratedDeriv_zero] at h₀
  unfold err
  simp only [fwdDiff_iter_eq_sum_shift,zsmul_eq_mul]
  refine (measurable_const.mul (Finset.measurable_sum _ fun k _ => measurable_const.mul ?_)).sub (hm n)
  exact h₀.comp (measurable_fst.prodMk (measurable_snd.add_const _))

/-- In mean, the `n`-th difference quotient with step `h` differs from the `n`-th derivative by
at most `n h S`, where `S` bounds the mean of the next derivative on `[x, x + n h]`. -/
theorem err_moment (f : Ω → ℝ → ℝ) (hf : ∀ w, ContDiff ℝ ∞ (f w))
    (hm : ∀ m, Measurable (fun p : Ω × ℝ => iteratedDeriv m (f p.1) p.2)) (hh : 0 < h) (n : ℕ)
    {x S : ℝ} (hS₀ : 0 ≤ S)
    (hS : ∀ τ ∈ Icc x (x + n * h), ∫⁻ w, ‖iteratedDeriv (n+1) (f w) τ‖ₑ ∂μ ≤ ENNReal.ofReal S) :
    ∫⁻ w, ‖err h n (f w) x‖ₑ ∂μ ≤ ENNReal.ofReal (n * h * S) := by
  induction n generalizing f x with
  | zero => simp [err_zero]
  | succ n ih =>
    let f' : Ω → ℝ → ℝ := fun w => deriv (f w)
    have hf' (w : Ω) : ContDiff ℝ ∞ (f' w) := by simpa using (hf w).iterate_deriv 1
    have hm' (m : ℕ) : Measurable (fun p : Ω × ℝ => iteratedDeriv m (f' p.1) p.2) := by
      simp only [f',← iteratedDeriv_succ']
      exact hm (m+1)
    have hI (s : ℝ) (hs : s ∈ Ioc 0 h) :
        ∫⁻ w, ‖err h n (f' w) (x + s)‖ₑ ∂μ ≤ ENNReal.ofReal (n * h * S) := by
      refine ih f' hf' hm' (x := x + s) fun τ hτ => ?_
      simp only [f',← iteratedDeriv_succ']
      refine hS τ ⟨by linarith [hτ.1,hs.1],?_⟩
      have := hτ.2
      push_cast
      nlinarith [hs.2]
    have hd (w : Ω) : ContDiff ℝ 1 (iteratedDeriv (n+1) (f w)) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((hf w).iterate_deriv (n+1)).of_le (by exact_mod_cast le_top (a := (1:ℕ∞)))
    have hpt (w : Ω) : ‖err h (n+1) (f w) x‖ₑ ≤
        ENNReal.ofReal h⁻¹ * (∫⁻ s in Ioc 0 h, ‖err h n (f' w) (x + s)‖ₑ) +
          ∫⁻ τ in Ioc 0 h, ‖iteratedDeriv (n+2) (f w) (x + τ)‖ₑ := by
      rw [err_succ (f w) (hf w) hh]
      refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [enorm_mul,Real.enorm_of_nonneg (inv_nonneg.mpr hh.le),
          intervalIntegral.integral_of_le hh.le]
        exact mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _
      · rw [enorm_mul,Real.enorm_of_nonneg (inv_nonneg.mpr hh.le),
          intervalIntegral.integral_of_le hh.le]
        have hb : ∀ s ∈ Ioc 0 h, ‖iteratedDeriv (n+1) (f w) (x + s) - iteratedDeriv (n+1) (f w) x‖ₑ ≤
            ∫⁻ τ in Ioc 0 h, ‖iteratedDeriv (n+2) (f w) (x + τ)‖ₑ := by
          intro s hs
          have := shift_le (iteratedDeriv (n+1) (f w)) (hd w) x hs.1.le hs.2
          simpa only [← iteratedDeriv_succ] using this
        calc ENNReal.ofReal h⁻¹ * ‖∫ s in Ioc 0 h,
              (iteratedDeriv (n+1) (f w) (x + s) - iteratedDeriv (n+1) (f w) x)‖ₑ
            ≤ ENNReal.ofReal h⁻¹ * ∫⁻ s in Ioc 0 h,
              ‖iteratedDeriv (n+1) (f w) (x + s) - iteratedDeriv (n+1) (f w) x‖ₑ :=
              mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _
          _ ≤ ENNReal.ofReal h⁻¹ * ∫⁻ s in Ioc 0 h,
              ∫⁻ τ in Ioc 0 h, ‖iteratedDeriv (n+2) (f w) (x + τ)‖ₑ :=
              mul_le_mul_right (setLIntegral_mono measurable_const hb) _
          _ = ∫⁻ τ in Ioc 0 h, ‖iteratedDeriv (n+2) (f w) (x + τ)‖ₑ := by
              rw [setLIntegral_const,Real.volume_Ioc,sub_zero,mul_comm _ (ENNReal.ofReal h),
                ← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le),inv_mul_cancel₀ hh.ne',
                ENNReal.ofReal_one,one_mul]
    have hm₁ : Measurable (fun w => ∫⁻ s in Ioc 0 h, ‖err h n (f' w) (x + s)‖ₑ) :=
      (((err_measurable f' hm' n).comp (measurable_fst.prodMk
        (measurable_const.add measurable_snd))).enorm).lintegral_prod_right'
    calc ∫⁻ w, ‖err h (n+1) (f w) x‖ₑ ∂μ
        ≤ ∫⁻ w, (ENNReal.ofReal h⁻¹ * (∫⁻ s in Ioc 0 h, ‖err h n (f' w) (x + s)‖ₑ) +
          ∫⁻ τ in Ioc 0 h, ‖iteratedDeriv (n+2) (f w) (x + τ)‖ₑ) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal h⁻¹ * (∫⁻ w, (∫⁻ s in Ioc 0 h, ‖err h n (f' w) (x + s)‖ₑ) ∂μ) +
          ∫⁻ w, (∫⁻ τ in Ioc 0 h, ‖iteratedDeriv (n+2) (f w) (x + τ)‖ₑ) ∂μ := by
          rw [lintegral_add_left (f := fun w => ENNReal.ofReal h⁻¹ *
            ∫⁻ s in Ioc 0 h, ‖err h n (f' w) (x + s)‖ₑ) (measurable_const.mul hm₁),
            lintegral_const_mul _ hm₁]
      _ = ENNReal.ofReal h⁻¹ * (∫⁻ s in Ioc 0 h, (∫⁻ w, ‖err h n (f' w) (x + s)‖ₑ ∂μ)) +
          ∫⁻ τ in Ioc 0 h, (∫⁻ w, ‖iteratedDeriv (n+2) (f w) (x + τ)‖ₑ ∂μ) := by
          congr 2
          · exact lintegral_lintegral_swap (((err_measurable f' hm' n).comp
              (measurable_fst.prodMk (measurable_const.add measurable_snd))).enorm).aemeasurable
          · exact lintegral_lintegral_swap (((hm (n+2)).comp
              (measurable_fst.prodMk (measurable_const.add measurable_snd))).enorm).aemeasurable
      _ ≤ ENNReal.ofReal h⁻¹ * ENNReal.ofReal (h * (n * h * S)) + ENNReal.ofReal (h * S) := by
          refine add_le_add (mul_le_mul_right (lintegral_Ioc_le hh.le hI) _)
            (lintegral_Ioc_le hh.le fun τ hτ => hS _ ⟨by linarith [hτ.1],?_⟩)
          have : (0:ℝ) ≤ n * h := by positivity
          push_cast
          nlinarith [hτ.2]
      _ = ENNReal.ofReal (((n+1:ℕ):ℝ) * h * S) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le),← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          congr 1
          field_simp
          push_cast
          ring

end Kpz.ThermalPressure.Difference

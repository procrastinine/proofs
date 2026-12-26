import Kpz.Transport.CutFourier
import Kpz.ThermalPressure.VarianceFourier

/-!
# The Fejér mean of a periodic function

A continuous function of the momentum is compared with the Fejér mean of its Fourier series.
The error is small as soon as the function has a modulus of continuity `a + b |k-l|`, where the
constant `a` does not have to vanish. Consequently two continuous functions with the same cosine and
sine coefficients are equal. The second part sums a function of the momentum of a site over the
momenta that belong to one momentum of a cell of `m` sites. This sum has the Fourier coefficients of
the function at the multiples of `m`, and it is determined by them (`fold_unique`).
-/

noncomputable section

open MeasureTheory Real Filter
open scoped Topology

namespace Kpz.ThermalPressure.Fejer
open Kpz.Transport Kpz.Fibre Kpz.ThermalTransport

/-- The coefficients of the Fejér mean of order `L` for a cosine series. -/
def weight (L j : ℕ) : ℝ := (if j = 0 then 1 else 2)*(1 - (j:ℝ)/L)

lemma weight_bounds {L j : ℕ} (hj : j < L) : 0 ≤ weight L j ∧ weight L j ≤ 2 := by
  have hL : (0:ℝ) < L := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have h₁ : (j:ℝ)/L ≤ 1 := (div_le_one hL).mpr (by exact_mod_cast hj.le)
  have h₂ : 0 ≤ (j:ℝ)/L := by positivity
  unfold weight
  split_ifs <;> constructor <;> linarith

/-- The Fejér quotient is a sum of cosines. -/
lemma fejerQ_sum (n : ℕ) {k : ℝ} (hk : 0 < Dk k) :
    fejerQ n k = ∑ j ∈ Finset.range n, (if j = 0 then 1 else 2)*((n:ℝ)-j)*cos (j*k) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fejerQ]
  | one =>
    have h : 1 - cos k ≠ 0 := by
      have := Dk_sq k
      nlinarith [sq_pos_of_pos hk]
    simp [fejerQ,h]
  | more n h₀ h₁ =>
    have h₂ : fejerQ n k = ∑ j ∈ Finset.range (n+1), (if j = 0 then 1 else 2)*((n:ℝ)-j)*cos (j*k) := by
      rw [Finset.sum_range_succ,← h₀,sub_self]; ring
    rw [fejerQ_step n hk,h₁,h₂,Finset.sum_range_succ _ (n+1),ite_eq_right (Nat.succ_ne_zero n)]
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine congrArg₂ (·+·) (Finset.sum_congr rfl fun j _ => ?_) ?_
    · push_cast; ring
    · push_cast; ring

/-- The Fejér quotient of order `L`, divided by `L`, is the sum of cosines with the weights of the
Fejér mean. -/
lemma kernel_sum {L : ℕ} (hL : 0 < L) {k : ℝ} (hk : 0 < Dk k) :
    fejerQ L k/L = ∑ j ∈ Finset.range L, weight L j*cos (j*k) := by
  have hL₀ : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [fejerQ_sum L hk,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold weight
  field_simp

/-- The first moment of the Fejér kernel, pointwise. -/
lemma kernel_moment {L : ℕ} (hL : 0 < L) {k : ℝ} (hk : |k| ≤ π) (hk₀ : k ≠ 0) :
    fejerQ L k/L*|k| ≤ 2*π^2/(1+L*|k|) := by
  have hL₀ : (0:ℝ) < L := by exact_mod_cast hL
  have hk₁ : 0 < |k| := abs_pos.mpr hk₀
  have hJ := Dk_ge_abs_jordan hk
  have h₁ : 2/π^2*k^2 ≤ 1 - cos k := by
    have h₂ := pow_le_pow_left₀ (by positivity) hJ 2
    rw [Dk_sq,mul_pow,sq_abs,div_pow] at h₂
    linarith [show (2:ℝ)^2/π^2*k^2 = 2*(2/π^2*k^2) by ring]
  have hk₂ : 0 < k^2 := by positivity
  have h₀ : 0 < 1 - cos k := lt_of_lt_of_le (by positivity) h₁
  obtain ⟨z,hz⟩ : ∃ z, z = L*|k| := ⟨_,rfl⟩
  have hz₀ : 0 < z := by rw [hz]; positivity
  have h₃ : 1 - cos (L*k) ≤ 2 := by linarith [neg_one_le_cos (L*k)]
  have h₄ : 1 - cos (L*k) ≤ z^2/2 := by
    have := one_sub_sq_div_two_le_cos (x := L*k)
    rw [hz,mul_pow,sq_abs]
    linarith [show (L*k)^2 = (L:ℝ)^2*k^2 by ring]
  have h₅ : 1 - cos (L*k) ≤ 4*z/(1+z) := by
    rw [le_div_iff₀ (by positivity)]
    have h₆ : 0 ≤ 1 - cos (L*k) := by linarith [cos_le_one (L*k)]
    rcases le_total z 1 with h | h
    · calc _ ≤ z^2/2*2 := mul_le_mul h₄ (by linarith) (by positivity) (by positivity)
        _ ≤ _ := by nlinarith
    · calc _ ≤ 2*(1+z) := mul_le_mul_of_nonneg_right h₃ (by positivity)
        _ ≤ _ := by linarith
  have h₆ : fejerQ L k ≤ 4*z/(1+z)/(2/π^2*k^2) := by
    unfold fejerQ
    exact div_le_div₀ (by positivity) h₅ (by positivity) h₁
  calc _ ≤ 4*z/(1+z)/(2/π^2*k^2)/L*|k| := by gcongr
    _ = _ := by
      rw [← hz,← sq_abs k,hz]
      field_simp
      ring

/-- The first moment of the Fejér kernel. -/
lemma kernel_first {L : ℕ} (hL : 0 < L) :
    Integrable (fun k => fejerQ L k/L*|k|) brillouin ∧
      ∫ k, fejerQ L k/L*|k| ∂brillouin ≤ 2*π*log (1+π*L)/L := by
  have hL₀ : (0:ℝ) < L := by exact_mod_cast hL
  have hπ := pi_pos
  obtain ⟨F,hF⟩ : ∃ F : ℝ → ℝ, F = fun k => 2*π^2/(1+L*|k|) := ⟨_,rfl⟩
  have hden (k : ℝ) : 0 < 1+L*|k| := by positivity
  have hFc : Continuous F := by
    rw [hF]
    exact continuous_const.div (continuous_const.add (continuous_const.mul continuous_abs))
      fun k => (hden k).ne'
  have hmem : ∀ᵐ k ∂brillouin, |k| ≤ π := by
    unfold brillouin
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
    exact abs_le.mpr ⟨hk.1.le,hk.2⟩
  have hb : ∀ᵐ k ∂brillouin, fejerQ L k/L*|k| ≤ F k := by
    filter_upwards [hmem,ae_brillouin_Dk] with k hk hD
    rw [hF]
    refine kernel_moment hL hk ?_
    rintro rfl
    simp [Dk] at hD
  have hn (k : ℝ) : 0 ≤ fejerQ L k/L*|k| := by
    have := fejerQ_nonneg L k
    positivity
  have hF₀ (k : ℝ) : 0 ≤ F k := by rw [hF]; positivity
  have hFi : Integrable F brillouin :=
    (integrable_const (2*π^2)).mono' hFc.aestronglyMeasurable (ae_of_all _ fun k => by
      rw [norm_of_nonneg (hF₀ k),hF]
      exact div_le_self (by positivity) (by linarith [show 0 ≤ (L:ℝ)*|k| by positivity]))
  have hi : Integrable (fun k => fejerQ L k/L*|k|) brillouin :=
    hFi.mono' (((measurable_fejerQ L).div_const _).mul measurable_id.abs).aestronglyMeasurable
      (hb.mono fun k hk => by rwa [norm_of_nonneg (hn k)])
  refine ⟨hi,(integral_mono_ae hi hFi hb).trans (le_of_eq ?_)⟩
  have hhalf : ∫ k in (0:ℝ)..π, F k = 2*π^2*(log (1+π*L)/L) := by
    have hd (k : ℝ) (hk : k ∈ Set.uIcc 0 π) :
        HasDerivAt (fun x => 2*π^2*(log (1+x*L)/L)) (F k) k := by
      rw [Set.uIcc_of_le hπ.le] at hk
      have h₁ : 0 < 1+k*L := by have := hk.1; positivity
      have h₂ := ((((hasDerivAt_id k).mul_const (L:ℝ)).const_add 1).log h₁.ne').div_const (L:ℝ)
      have h₃ := h₂.const_mul (2*π^2)
      refine h₃.congr_deriv ?_
      rw [hF]
      simp only [id_eq,abs_of_nonneg hk.1]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hFc.intervalIntegrable _ _)]
    simp
  have hneg : ∫ k in (-π)..0, F k = ∫ k in (0:ℝ)..π, F k := by
    have h₁ := intervalIntegral.integral_comp_neg (a := 0) (b := π) F
    rw [neg_zero] at h₁
    rw [← h₁]
    refine intervalIntegral.integral_congr fun k _ => ?_
    simp only [hF,abs_neg]
  rw [brillouin,integral_smul_measure,← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable (-π) 0)
      (hFc.intervalIntegrable 0 π),hneg,hhalf,smul_eq_mul,ENNReal.toReal_ofReal (by positivity)]
  field_simp
  ring

section Mean
variable {V : ℝ → ℝ}

/-- The integral of an odd function over the circle vanishes. -/
lemma circle_odd {f : ℝ → ℝ} (hf : Function.Odd f) : ∫ p, f p ∂circleMeasure = 0 := by
  rw [circleMeasure,← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  have h₁ := intervalIntegral.integral_comp_neg (a := -π) (b := π) f
  rw [neg_neg] at h₁
  have h₂ : ∫ p in (-π)..π, f (-p) = -∫ p in (-π)..π, f p := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun p _ => hf p
  linarith

lemma sine_zero (he : Function.Even V) (x : ℝ) : ∫ p, sin (x*p)*V p ∂circleMeasure = 0 :=
  circle_odd fun p => by simp only [he p,mul_neg,sin_neg,neg_mul]

lemma cosine_zero (ho : Function.Odd V) (x : ℝ) : ∫ p, cos (x*p)*V p ∂circleMeasure = 0 :=
  circle_odd fun p => by simp only [ho p,mul_neg,cos_neg]

/-- The cosine coefficients of a translate of a periodic function. -/
lemma coefficient_translate (hV : Continuous V) (hp : Function.Periodic V (2*π)) (j : ℤ) (k : ℝ) :
    ∫ p in (-π)..π, cos (j*p)*V (p+k) = cos (j*k)*(∫ p in (-π)..π, cos (j*p)*V p) +
      sin (j*k)*∫ p in (-π)..π, sin (j*p)*V p := by
  have h₁ : ∫ p in (-π)..π, cos (j*p)*V (p+k) =
      ∫ p in (-π+k)..(π+k), cos (j*(p-k))*V p := by
    rw [← intervalIntegral.integral_comp_add_right (fun p => cos (j*(p-k))*V p) k]
    refine intervalIntegral.integral_congr fun p _ => ?_
    rw [add_sub_cancel_right]
  have hper : Function.Periodic (fun p => cos (j*(p-k))*V p) (2*π) := by
    intro p
    simp only
    rw [hp p,show (j:ℝ)*(p+2*π-k) = j*(p-k)+j*(2*π) by ring,cos_add_int_mul_two_pi]
  have h₂ : ∫ p in (-π+k)..(π+k), cos (j*(p-k))*V p = ∫ p in (-π)..π, cos (j*(p-k))*V p := by
    have h₃ := hper.intervalIntegral_add_eq (-π+k) (-π)
    rw [show -π+k+2*π = π+k by ring,show -π+2*π = π by ring] at h₃
    exact h₃
  rw [h₁,h₂,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine intervalIntegral.integral_congr fun p _ => ?_
  rw [mul_sub,cos_sub]
  ring

/-- The Fejér mean of order `L` at the momentum `k`. -/
def mean (V : ℝ → ℝ) (L : ℕ) (k : ℝ) : ℝ :=
  ∑ j ∈ Finset.range L, weight L j*((2*π)⁻¹*(cos (j*k)*(∫ p, cos (j*p)*V p ∂circleMeasure) +
    sin (j*k)*∫ p, sin (j*p)*V p ∂circleMeasure))

/-- The Fejér mean as the average of the translates against the kernel. -/
lemma mean_kernel (hV : Continuous V) (hp : Function.Periodic V (2*π)) {L : ℕ} (hL : 0 < L) (k : ℝ) :
    ∫ p, fejerQ L p/L*V (p+k) ∂brillouin = mean V L k := by
  have hπ := pi_pos
  have h₁ : ∫ p, fejerQ L p/L*V (p+k) ∂brillouin =
      ∫ p, (∑ j ∈ Finset.range L, weight L j*cos (j*p))*V (p+k) ∂brillouin := by
    refine integral_congr_ae ?_
    filter_upwards [ae_brillouin_Dk] with p hp
    rw [kernel_sum hL hp]
  rw [h₁,brillouin,integral_smul_measure,← intervalIntegral.integral_of_le (by linarith),
    ENNReal.toReal_ofReal (by positivity)]
  simp only [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun j _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _,smul_eq_mul,Finset.mul_sum]
  unfold mean
  refine Finset.sum_congr rfl fun j _ => ?_
  have h₂ := coefficient_translate hV hp j k
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  push_cast at h₂
  rw [h₂,circleMeasure,← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_of_le (by linarith)]
  field_simp

/-- **The error of the Fejér mean** at a momentum `k` where the function has the modulus of
continuity `a + b |k-l|`. -/
theorem mean_error (hV : Continuous V) (hp : Function.Periodic V (2*π)) {a b : ℝ} (hb : 0 ≤ b) {k : ℝ} (h : ∀ l, |V k - V l| ≤ a + b*|k-l|) {L : ℕ} (hL : 0 < L) :
    |V k - mean V L k| ≤ a + b*(2*π*log (1+π*L)/L) := by
  have hL₀ : (0:ℝ) < L := by exact_mod_cast hL
  have hn (p : ℝ) : 0 ≤ fejerQ L p/L := div_nonneg (fejerQ_nonneg L p) hL₀.le
  have h₀ := fejerQ_coeff L 0
  simp only [Int.cast_zero,zero_mul,cos_zero,one_mul,abs_zero,sub_zero,
    max_eq_left hL₀.le] at h₀
  have hi : Integrable (fun p => fejerQ L p/L) brillouin := h₀.1.div_const _
  have h₁ : ∫ p, fejerQ L p/L ∂brillouin = 1 := by
    rw [integral_div,h₀.2,div_self hL₀.ne']
  obtain ⟨hm,hm'⟩ := kernel_first hL
  have hv : Integrable (fun p => fejerQ L p/L*V (p+k)) brillouin := by
    obtain ⟨B,hB⟩ := (hp.isBounded_of_continuous (by positivity) hV).exists_norm_le
    exact hi.mul_bdd (c := B) (hV.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun p => hB _ ⟨_,rfl⟩)
  have hd : V k - mean V L k = ∫ p, fejerQ L p/L*(V k - V (p+k)) ∂brillouin := by
    rw [← mean_kernel hV hp hL k]
    simp only [mul_sub]
    refine Eq.trans ?_ (integral_sub (hi.mul_const (V k)) hv).symm
    rw [integral_mul_const,h₁,one_mul]
  rw [hd]
  have hbound : Integrable (fun p => a*(fejerQ L p/L) + b*(fejerQ L p/L*|p|)) brillouin :=
    (hi.const_mul a).add (hm.const_mul b)
  have hle : ‖∫ p, fejerQ L p/L*(V k - V (p+k)) ∂brillouin‖ ≤
      ∫ p, (a*(fejerQ L p/L) + b*(fejerQ L p/L*|p|)) ∂brillouin :=
    norm_integral_le_of_norm_le hbound (ae_of_all _ fun p => ?_)
  refine (norm_eq_abs _).symm.le.trans (hle.trans ?_)
  rotate_left
  · rw [norm_mul,norm_of_nonneg (hn p),norm_eq_abs]
    have h₂ := h (p+k)
    rw [show k-(p+k) = -p by ring,abs_neg] at h₂
    calc _ ≤ fejerQ L p/L*(a+b*|p|) := mul_le_mul_of_nonneg_left h₂ (hn p)
      _ = _ := by ring
  · have h₂ : ∫ p, (a*(fejerQ L p/L) + b*(fejerQ L p/L*|p|)) ∂brillouin =
        a + b*∫ p, fejerQ L p/L*|p| ∂brillouin := by
      refine (integral_add (hi.const_mul a) (hm.const_mul b)).trans ?_
      rw [integral_const_mul a,integral_const_mul b,h₁,mul_one]
    rw [h₂]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm' hb)

/-- A continuous periodic function has a modulus of the form `ε + b |k-l|` at every point `k`, for
every `ε`. -/
lemma periodic_modulus (hV : Continuous V) (hp : Function.Periodic V (2*π)) (k : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ b : ℝ, 0 ≤ b ∧ ∀ l, |V k - V l| ≤ ε + b*|k-l| := by
  have hπ := pi_pos
  obtain ⟨B,hB⟩ := (hp.isBounded_of_continuous (by positivity) hV).exists_norm_le
  have hB' (k : ℝ) : |V k| ≤ B := hB _ ⟨k,rfl⟩
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB' 0)
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hV.continuousAt (x := k)) ε hε
  refine ⟨2*B/δ,by positivity,fun l => ?_⟩
  rcases lt_or_ge |k-l| δ with hk | hk
  · have h₁ := h (x := l) (by rwa [dist_comm,dist_eq])
    rw [dist_comm,dist_eq] at h₁
    have : 0 ≤ 2*B/δ*|k-l| := by positivity
    linarith
  · have h₁ : 2*B ≤ 2*B/δ*|k-l| := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
    have h₂ := abs_sub (V k) (V l)
    linarith [hB' k,hB' l]

/-- **Continuous periodic functions with the same Fourier coefficients are equal.** -/
theorem coefficients_unique {W : ℝ → ℝ} (hV : Continuous V) (hp : Function.Periodic V (2*π))
    (hW : Continuous W) (hp' : Function.Periodic W (2*π))
    (h : ∀ j : ℕ, ∫ p, cos (j*p)*V p ∂circleMeasure = ∫ p, cos (j*p)*W p ∂circleMeasure)
    (h' : ∀ j : ℕ, ∫ p, sin (j*p)*V p ∂circleMeasure = ∫ p, sin (j*p)*W p ∂circleMeasure) :
    V = W := by
  funext k
  have hmean (L : ℕ) : mean V L k = mean W L k := by unfold mean; simp only [h,h']
  refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨b,hb,hb'⟩ := periodic_modulus hV hp k (by positivity : 0 < ε/4)
  obtain ⟨c,hc,hc'⟩ := periodic_modulus hW hp' k (by positivity : 0 < ε/4)
  have hlim : Tendsto (fun L : ℕ => (b+c)*(2*π*log (1+π*L)/L)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun x : ℝ => log x/x) atTop (𝓝 0) := by
      simpa using (isLittleO_log_id_atTop).tendsto_div_nhds_zero
    have h₂ : Tendsto (fun L : ℕ => 1+π*(L:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop pi_pos)
    have h₃ : Tendsto (fun L : ℕ => (1+π*(L:ℝ))/L) atTop (𝓝 (0+π)) := by
      refine ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).add_const π).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with L hL
      have : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
      field_simp
    have h₄ := (((h₁.comp h₂).mul h₃).const_mul (2*π)).const_mul (b+c)
    simp only [zero_mul,mul_zero] at h₄
    refine h₄.congr fun L => ?_
    simp only [Function.comp_apply]
    have : 1+π*(L:ℝ) ≠ 0 := by positivity
    field_simp
  obtain ⟨L,hL,hL₀⟩ := ((hlim.eventually (ge_mem_nhds (by positivity : 0 < ε/2))).and
    (eventually_gt_atTop 0)).exists
  have h₁ := mean_error hV hp hb hb' hL₀
  have h₂ := mean_error hW hp' hc hc' hL₀
  rw [abs_sub_comm,← hmean L] at h₂
  have h₃ := abs_sub_le (V k) (mean V L k) (W k)
  rw [zero_add]
  linarith [show (b+c)*(2*π*log (1+π*L)/L) = b*(2*π*log (1+π*L)/L) + c*(2*π*log (1+π*L)/L) by ring]

end Mean

section Fold
variable {V : ℝ → ℝ}

/-- The sum over the momenta of a site that belong to the momentum `θ` of a cell of `m` sites. -/
def fold (m : ℕ) (V : ℝ → ℝ) (θ : ℝ) : ℝ := ∑ j ∈ Finset.range m, V ((θ + 2*π*j)/m)

lemma fold_continuous (m : ℕ) (hV : Continuous V) : Continuous (fold m V) := by
  unfold fold
  exact continuous_finsetSum _ fun j _ => hV.comp (by fun_prop)

lemma fold_shift {m : ℕ} [NeZero m] (hp : Function.Periodic V (2*π)) (θ : ℝ) :
    ∑ j ∈ Finset.range m, V ((θ + 2*π*(j+1:ℕ))/m) = fold m V θ := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have h₁ := Finset.sum_range_succ (fun j : ℕ => V ((θ + 2*π*j)/m)) m
  have h₂ := Finset.sum_range_succ' (fun j : ℕ => V ((θ + 2*π*j)/m)) m
  have h₃ : V ((θ + 2*π*m)/m) = V ((θ + 2*π*(0:ℕ))/m) := by
    rw [← hp ((θ + 2*π*(0:ℕ))/m)]
    congr 1
    push_cast
    field_simp
    ring
  rw [h₁,h₃] at h₂
  exact (add_right_cancel h₂).symm

lemma fold_periodic {m : ℕ} [NeZero m] (hp : Function.Periodic V (2*π)) :
    Function.Periodic (fold m V) (2*π) := by
  intro θ
  rw [← fold_shift hp θ]
  unfold fold
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  push_cast
  ring

private lemma fold_term (m : ℕ) [NeZero m] (V : ℝ → ℝ) {φ : ℝ → ℝ} (hφ : Function.Periodic φ (2*π))
    (x : ℤ) (j : ℕ) : ∫ θ in (-π)..π, φ (x*θ)*V ((θ + 2*π*j)/m) =
      m*∫ p in ((-π + 2*π*(j:ℝ))/m)..((-π + 2*π*((j+1:ℕ):ℝ))/m), φ ((x*m:ℤ)*p)*V p := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have h₁ := intervalIntegral.integral_comp_div_add (a := -π) (b := π)
    (fun p => φ ((x*m:ℤ)*p)*V p) hm (2*π*j/m)
  rw [smul_eq_mul,show -π/m + 2*π*j/m = (-π + 2*π*(j:ℝ))/m by ring,
    show π/m + 2*π*j/m = (-π + 2*π*((j+1:ℕ):ℝ))/m by push_cast; ring] at h₁
  rw [← h₁]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h₂ : θ/m + 2*π*j/m = (θ + 2*π*j)/m := by ring
  have h₃ : ((x*m:ℤ):ℝ)*((θ + 2*π*j)/m) = x*θ + ((x*j:ℤ):ℝ)*(2*π) := by
    push_cast; field_simp
  change φ (x*θ)*V ((θ + 2*π*j)/m) = φ ((x*m:ℤ)*(θ/m + 2*π*j/m))*V (θ/m + 2*π*j/m)
  rw [h₂,h₃,hφ.int_mul]

/-- The Fourier coefficients of the sum over the momenta of one cell. Here `φ` is the cosine or the
sine. -/
lemma fold_coefficient {m : ℕ} [NeZero m] (hV : Continuous V) (hp : Function.Periodic V (2*π))
    {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ : Function.Periodic φ (2*π)) (x : ℤ) :
    ∫ θ, φ (x*θ)*fold m V θ ∂circleMeasure = m*∫ p, φ ((x*m:ℤ)*p)*V p ∂circleMeasure := by
  have hπ := pi_pos
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  obtain ⟨f,hf⟩ : ∃ f : ℝ → ℝ, f = fun p => φ ((x*m:ℤ)*p)*V p := ⟨_,rfl⟩
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hfp : Function.Periodic f (2*π) := by
    intro p
    rw [hf]
    simp only
    rw [hp p,mul_add,hφ.int_mul]
  obtain ⟨a,ha⟩ : ∃ a : ℕ → ℝ, a = fun j : ℕ => (-π + 2*π*(j:ℝ))/m := ⟨_,rfl⟩
  have h₁ (j : ℕ) : ∫ θ in (-π)..π, φ (x*θ)*V ((θ + 2*π*j)/m) =
      m*∫ p in (a j)..(a (j+1)), f p := by
    rw [hf,ha]
    exact fold_term m V hφ x j
  rw [circleMeasure,← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_of_le (by linarith)]
  unfold fold
  simp only [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  simp only [h₁]
  rw [← Finset.mul_sum,intervalIntegral.sum_integral_adjacent_intervals
    fun j _ => hfc.intervalIntegrable _ _]
  have h₃ := hfp.intervalIntegral_add_eq (a 0) (-π)
  have h₄ : a 0 + 2*π = a m := by rw [ha]; simp only; push_cast; field_simp; ring
  rw [h₄,show -π+2*π = π by ring] at h₃
  rw [h₃,hf]

/-- **A sum over the momenta of one cell is determined by its coefficients.** -/
theorem fold_unique {m : ℕ} [NeZero m] {W : ℝ → ℝ} (hW : Continuous W)
    (hp' : Function.Periodic W (2*π)) (hV : Continuous V) (hp : Function.Periodic V (2*π)) {a b : ℝ}
    (h : ∀ x : ℤ, a*∫ θ, cos (x*θ)*W θ ∂circleMeasure =
      b*∫ k, cos ((x*m:ℤ)*k)*V k ∂circleMeasure)
    (h' : ∀ x : ℤ, a*∫ θ, sin (x*θ)*W θ ∂circleMeasure =
      b*∫ k, sin ((x*m:ℤ)*k)*V k ∂circleMeasure) (θ : ℝ) :
    m*(a*W θ) = b*fold m V θ := by
  have hper (r : ℝ) {V : ℝ → ℝ} (hV : Function.Periodic V (2*π)) :
      Function.Periodic (fun θ => r*V θ) (2*π) := fun θ => by simp only; rw [hV θ]
  have hterm {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ : Function.Periodic φ (2*π)) (j : ℕ)
      (h : a*∫ θ, φ ((j:ℤ)*θ)*W θ ∂circleMeasure =
        b*∫ k, φ (((j:ℤ)*m:ℤ)*k)*V k ∂circleMeasure) :
      ∫ θ, φ (j*θ)*((m*a)*W θ) ∂circleMeasure = ∫ θ, φ (j*θ)*(b*fold m V θ) ∂circleMeasure := by
    have h₂ := fold_coefficient (m := m) hV hp hφc hφ j
    simp only [mul_left_comm (φ _)]
    rw [integral_const_mul,integral_const_mul]
    push_cast at h h₂ ⊢
    rw [h₂,mul_assoc,h]
    ring
  have h₁ := coefficients_unique (V := fun θ => (m*a)*W θ) (W := fun θ => b*fold m V θ)
    (hW.const_mul _) (hper _ hp') ((fold_continuous m hV).const_mul _) (hper _ (fold_periodic hp))
    (fun j => hterm continuous_cos cos_periodic j (h j))
    (fun j => hterm continuous_sin sin_periodic j (h' j))
  rw [← mul_assoc]
  exact congrFun h₁ θ

end Fold

end Kpz.ThermalPressure.Fejer

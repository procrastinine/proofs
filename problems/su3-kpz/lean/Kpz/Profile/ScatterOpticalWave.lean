import Kpz.Profile.ScatterOpticalMeasure

/-!
# The current transform at arbitrary momentum and frequency scales

The finite-scale identity for the moment kernel is valid at zero
momentum as well. The total current mass controls short times, so
a single remainder estimate applies over the entire time axis.
-/
noncomputable section
open Matrix Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

namespace Optical

lemma wave_le_square (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {N : ℝ} (hn : 0 < N) (p : ℝ) : wave q N p ≤ N^2 := by
  unfold wave
  split
  · rw [currentWave,div_le_iff₀ (by positivity)]
    refine (integral_mono (finite_kernel _) (integrable_const ((N^3)^2))
      (kernT_le _)).trans_eq ?_
    rw [integral_const,smul_eq_mul,Measure.real,Ik_univ hH h0 ht]
    norm_num
    ring
  exact sq_nonneg N

private lemma kernel_scale {v : ℝ} (hv : 0 < v) (t w : ℝ) :
    kernT t (w/v) = v^2 * kernT (|t|/v) w := by
  by_cases hw : w = 0
  · simp [kernT,hw,div_pow]
    field_simp
  have he : Real.cos (w*(|t|/v)) = Real.cos (w/v*t) := by
    rcases abs_cases t with ⟨ht,_⟩|⟨ht,_⟩
    · rw [ht,show w*(t/v) = w/v*t by ring]
    rw [ht,show w*(-t/v) = -(w/v*t) by ring,Real.cos_neg]
  rw [kernT,ite_eq_right (div_ne_zero hw hv.ne'),kernT,ite_eq_right hw,he]
  field_simp

lemma scaled_kernel {v : ℝ} (hv : 0 < v) (μ : Measure ℝ) (t : ℝ) :
    (∫ y, kernT t y ∂rescaled μ v) = v^(4/3:ℝ) * ∫ w, kernT (|t|/v) w ∂μ := by
  rw [rescaled_integral hv _ (measurable_kernT t)]
  simp_rw [kernel_scale hv,integral_const_mul,←mul_assoc]
  rw [← Real.rpow_natCast v 2, ←Real.rpow_add hv]
  norm_num

lemma scaled_wave (q : Matrix (Fin d) (Fin d) ℂ) {v k t : ℝ}
    (hv : 0 < v) (hk : |k| ≤ Real.pi) (ht : t ≠ 0) :
    (∫ y, kernT t y ∂rescaled (Ik q k) v) = 2 * |t|^(4/3:ℝ) *
      wave q ((|t|/v)^(1/3:ℝ)) (k/v^(2/3:ℝ)*|t|^(2/3:ℝ)) := by
  let N := (|t|/v)^(1/3:ℝ)
  have ht' := abs_pos.mpr ht
  have hs : 0 < |t|/v := by positivity
  have hn : 0 < N := by unfold N; positivity
  have hp : k/v^(2/3:ℝ)*|t|^(2/3:ℝ) = k*N^2 := by
    unfold N
    rw [scale_square hs,Real.div_rpow ht'.le hv.le]
    ring
  have hzone : |k*N^2| ≤ Real.pi*N^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg N)]
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  rw [scaled_kernel hv, hp, wave, ite_eq_left hzone, currentWave,
    mul_div_cancel_right₀ _ (by positivity)]
  change _ = 2*|t|^(4/3:ℝ) * ((∫ w, kernT (N^3) w ∂Ik q k) / (2*N^4))
  unfold N
  rw [scale_cube hs,scale_fourth hs,Real.div_rpow ht'.le hv.le]
  field_simp

lemma zero_kernel (μ : Measure ℝ) : (∫ x, kernT 0 x ∂μ) = 0 := by
  simp [kernT]

end Optical

open Optical

namespace StrongLimit

/-- A power rate with no restriction from below on the scale. -/
theorem full_rate (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < C ∧ ∀ N : ℝ, 0 < N →
      ∀ p, |wave q N p-G p| ≤ C*N^(-(3*δ)) := by
  obtain ⟨c,B,hc,hB,hb⟩ := h.rate
  obtain ⟨A,hA,ha⟩ := h.bounded hd hH h0 ht
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hb.and (eventually_ge_atTop (1:ℝ)))
  have hr := (hR R le_rfl).2
  have hr' : 0 < R := by linarith
  have ha' : 0 < A := by linarith
  let δ := min (c/3) (1/2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : 3*δ ≤ c := by linarith [show δ ≤ c/3 from min_le_left _ _]
  let C := B + (R^2+A)*R^(3*δ)
  refine ⟨δ,C,hδ,min_le_right _ _,by unfold C; positivity,fun N hN p => ?_⟩
  rcases le_total R N with hn|hn
  · refine ((hR N hn).1 p).trans (mul_le_mul ?_ ?_ (by positivity) (by unfold C; positivity))
    · exact le_add_of_nonneg_right (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (hr.trans hn) (neg_le_neg hδ')
  have hsmall : |wave q N p-G p| ≤ R^2+A := by
    rw [abs_le]
    constructor <;> nlinarith [wave_nonneg q N p, wave_le_square hH h0 ht hN p, h.nonneg p,ha p]
  refine hsmall.trans ?_
  rw [Real.rpow_neg hN.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN.le hn (by positivity : 0 ≤ 3*δ))
    (by positivity : 0 ≤ R^2+A)).trans (le_add_of_nonneg_left hB.le)

/-- The normalized current transform has a uniform power remainder
for all time arguments, including the origin. -/
theorem optical_transform (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < C ∧ ∀ k v : ℝ, 0 < v → |k| ≤ Real.pi →
      ∀ t : ℝ, |(∫ x, kernT t x ∂rescaled (Ik q k) v) -
        2*|t|^(4/3:ℝ)*G (k/v^(2/3:ℝ)*|t|^(2/3:ℝ))| ≤
          C*v^δ*|t|^((4/3:ℝ)-δ) := by
  obtain ⟨δ,B,hδ,hδ',hB,hb⟩ := h.full_rate hd hH h0 ht
  refine ⟨δ,2*B,hδ,hδ',by positivity,fun k v hv hk t => ?_⟩
  by_cases ht0 : t = 0
  · rw [ht0,zero_kernel,abs_zero,Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0),mul_zero,zero_mul,
      sub_zero,abs_zero]
    positivity
  have hu := abs_pos.mpr ht0
  have hs : 0 < |t|/v := by positivity
  rw [scaled_wave q hv hk ht0,←mul_sub,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ 2*|t|^(4/3:ℝ))]
  refine (mul_le_mul_of_nonneg_left (hb _ (by positivity) _) (by positivity)).trans_eq ?_
  rw [scale_rate hs,show (3*δ)/3 = δ by ring,Real.div_rpow hu.le hv.le,
    Real.rpow_neg hv.le,div_inv_eq_mul,Real.rpow_sub hu,Real.rpow_neg hu.le]
  ring

end StrongLimit
end Kpz.Profile

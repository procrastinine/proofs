module

public import Squeezing.DiffuseLimit

@[expose] public section

/-!
# Exactly when the noise falls below all fixed readout costs
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
variable {n : ℕ → ℕ} {ρ : ∀ i, Op (n i)} {r s e : ℕ → ℝ}

namespace Tracking
variable (h : Tracking ρ r s e)
include h

theorem gain_iff : Vanishing ρ ↔ Tendsto (fun i => r i * |s i|) atTop atTop := by
  constructor
  · rintro ⟨q,hq,hw⟩
    apply tendsto_atTop.mpr
    intro C
    have he := hq.mul_const ((C+1)^2)
    rw [zero_mul] at he
    have hm : (1:ℝ)/2 < 1 := by norm_num
    filter_upwards [hw,h.finite,h.positive,h.upper,h.small.eventually_le_const zero_lt_one,
      h.lower_limit.eventually_const_lt hm,he.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)]
      with i hi hf hp hu hs hl ht
    by_contra! hc
    have hh : factor (r i) (s i) ≤ C+1 := by
      rw [factor_eq]
      exact add_le_add hc.le ((mul_le_of_le_one_right hp.le (root_le_one _)).trans hu)
    have hb : 0 ≤ factor (r i) (s i) := div_nonneg hp.le (root_pos _).le
    exact ht.not_ge (hl.le.trans (mul_le_mul (hf.lower hs hi)
      (pow_le_pow_left₀ hb hh 2) (sq_nonneg _) (hf.centered.witness_nonnegative hi)))
  intro ht
  have hf : Tendsto (fun i => factor (r i) (s i)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ht
    filter_upwards [h.positive] with i hi
    rw [factor_eq]
    exact le_add_of_nonneg_right (mul_nonneg hi.le (root_pos _).le)
  refine ⟨_,?_,h.witness⟩
  have he := h.upper_limit.mul (hf.inv_tendsto_atTop.pow 2)
  norm_num at he
  apply he.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i hi
  simp only [mul_inv_cancel_right₀ (pow_ne_zero 2 hi.ne')]

theorem large_response (ht : Tendsto (fun i => r i * |s i|) atTop atTop) :
    Tendsto (fun i => Mixed.cost (ρ i) * (r i * |s i|)^2) atTop (𝓝 1) := by
  have hh : Tendsto (fun i => r i * root (s i) / (r i * |s i|)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ht.inv_tendsto_atTop
    · filter_upwards [h.positive] with i hi
      exact div_nonneg (mul_nonneg hi.le (root_pos _).le) (mul_nonneg hi.le (abs_nonneg _))
    filter_upwards [h.positive,h.upper] with i hi hu
    rw [Pi.inv_apply,←one_div]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right hi.le (root_le_one _)).trans hu)
      (mul_nonneg hi.le (abs_nonneg _))
  have he := h.law.div ((hh.const_add 1).pow 2) (by norm_num)
  norm_num at he
  apply he.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0),h.positive] with i hp hi
  have hr := root_pos (s i)
  have hv : 0 < r i * |s i| + r i * root (s i) := by positivity
  rw [Pi.div_apply,factor_eq,←div_self hp.ne',←add_div]
  field_simp

theorem clock {t : ℕ → ℝ} {d : ℝ} (hd : d ≠ 0)
    (hs : ∀ i, s i = shear (r i) d (t i)) (hp : 0 < p)
    (hr : Tendsto r atTop (𝓝 p)) (ht : Tendsto t atTop atTop) :
    Vanishing ρ ∧ Tendsto (fun i => t i ^2 * Mixed.cost (ρ i)) atTop
      (𝓝 (4/(p^4*d^2))) := by
  have hg : Tendsto (fun i => r i * |s i|) atTop atTop := by
    have hu := ht.atTop_mul_pos (by positivity : 0 < p^2 * |d| / 2)
      (((hr.pow 2).mul_const |d|).div_const 2)
    apply hu.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0),h.positive] with i hv hi
    rw [hs,shear,abs_mul,abs_of_pos hv,abs_div,abs_mul,abs_of_pos hi,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  refine ⟨h.gain_iff.mpr hg,?_⟩
  have he := ((h.large_response hg).const_mul 4).div ((hr.pow 4).mul_const (d^2)) (by positivity)
  rw [mul_one] at he
  apply he.congr'
  filter_upwards [h.positive] with i hi
  rw [Pi.div_apply,hs,mul_pow (r i) |shear (r i) d (t i)|,sq_abs,shear]
  field_simp
  ring

end Tracking

end Squeezing.DiffuseSpin

module

public import Squeezing.PolarizationWindow

@[expose] public section

/-!
# An uncertainty obstruction for small initial signals
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {p s R : ℕ → ℝ} {K C a : ℝ}

theorem signal_test {m : ℕ} {σ : Op (m+2)} {b t r : ℝ}
    (ht : ProductCost.Transfer σ b t r) (hs : magnetization σ ≠ 0)
    (hp : 0 < b) (hr : 0 ≤ r) (hC : |t/Real.sqrt (particles m)| ≤ C)
    (hK : b*Real.sqrt (particles m)+r ≤ K) :
    1 ≤ trialCost σ * (2+(C*K)^2) := by
  have hn := size_pos m
  have he : |t*(|b|+r/Real.sqrt (particles m))| ≤ C*K := by
    rw [abs_of_pos hp,show t*(b+r/Real.sqrt (particles m)) =
        t/Real.sqrt (particles m)*(b*Real.sqrt (particles m)+r) by field_simp,
      abs_mul,abs_of_nonneg (show 0 ≤ b*Real.sqrt (particles m)+r by positivity)]
    exact mul_le_mul hC hK (by positivity) ((abs_nonneg _).trans hC)
  have hf := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hf
  exact (ht.uncertainty hs).trans (mul_le_mul (ht.centered.cost_bounds hs).2
    (by gcongr) (by positivity) ht.centered.trial_nonnegative)

theorem Reading.unbounded (h : Reading ρ p s R)
    (hv : Vanishing (fun k => ρ k)) (hr : ∀ᶠ k in atTop, 0 ≤ R k)
    (hb : ∀ᶠ k in atTop, |s k/Real.sqrt (particles (n k))| ≤ C) :
    Tendsto (fun k => p k*Real.sqrt (particles (n k))+R k) atTop atTop := by
  obtain ⟨hs,he⟩ := (vanishing_iff h.centered).mp hv
  apply tendsto_atTop.mpr
  intro L
  have hx := he.mul_const (2+(C*L)^2)
  rw [zero_mul] at hx
  filter_upwards [h.positive,h.finite,hs,hr,hb,hx.eventually_lt_const zero_lt_one]
    with k hp hk hm hr' hb' ht
  exact le_of_not_ge fun hu => ht.not_ge (signal_test hk hm hp hr' hb' hu)

def price (B y : ℝ) := B+Real.log (2+y^2)

theorem price_mono {x y : ℝ} (B : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) :
    price B x ≤ price B y :=
  add_le_add le_rfl (Real.log_le_log (by positivity) (by gcongr))

theorem price_slow (B : ℝ) (hB : 0 ≤ B) :
    Tendsto (fun y : ℝ => price B y/y^(1/3:ℝ)) atTop (𝓝 0) := by
  have hr : (0:ℝ) < 1/3 := by norm_num
  have hl := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have hb := (tendsto_const_nhds (x:=B + Real.log 3)).div_atTop (tendsto_rpow_atTop hr)
  have he := hb.add (hl.const_mul 2)
  rw [mul_zero,zero_add] at he
  apply squeeze_zero' _ _ he
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have h : 0 < x := zero_lt_one.trans_le hx
    exact div_nonneg (add_nonneg hB (Real.log_nonneg (by linarith only [sq_nonneg x])))
      (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have h : 0 < x := zero_lt_one.trans_le hx
  rw [←mul_div_assoc,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := Real.log_le_log (by positivity : (0:ℝ)<2+x^2)
    (by nlinarith only [hx] : 2+x^2 ≤ 3*x^2)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat] at hh
  unfold price
  linarith only [hh]

def LogBound (n : ℕ → ℕ) (p R : ℕ → ℝ) :=
  ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ᶠ k in atTop,
    0 ≤ R k ∧ R k ≤ A*price B (p k*Real.sqrt (particles (n k)))

theorem LogBound.regime (h : LogBound n p R)
    (hp : Tendsto (fun k => p k*Real.sqrt (particles (n k))) atTop atTop) :
    Regime n p R := by
  obtain ⟨A,B,hA,hB,he⟩ := h
  refine ⟨(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp hp,?_⟩
  have hh := ((price_slow B hB).comp hp).const_mul A
  rw [mul_zero] at hh
  apply squeeze_zero' _ _ hh
  · filter_upwards [he,hp.eventually (eventually_gt_atTop 0)] with k hk ht
    exact div_nonneg hk.1 (Real.rpow_nonneg ht.le _)
  filter_upwards [he,hp.eventually (eventually_gt_atTop 0)] with k hk ht
  rw [Function.comp_apply,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hk.2 (Real.rpow_nonneg ht.le _)

end Squeezing.Polarization

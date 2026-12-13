module

public import Squeezing.RadiusSupport
public import Squeezing.RadiusGrowth

@[expose] public section

/-!
# Conserved energy estimates for the fully polarized initial state
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

variable {v : Space N}

theorem Low.energy (hv : Low 4 v) (ha : Averages A d) (hb : Mixer B Δ K) :
    expval (G (profile A B) Δ (N*d)) v ≤ 20*K*(N*d) * ‖v‖^2 := by
  have h := hv.M_norm (zero_le_one.trans ha.scale) (by norm_num)
  have he := (eval_le_norm (M N (N*d)) v).trans (mul_le_mul_of_nonneg_left h (norm_nonneg v))
  refine (G_upper ha hb v).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he hb.positive.le,
    mul_le_mul_of_nonneg_right ha.scale (mul_nonneg hb.positive.le (sq_nonneg ‖v‖))]

theorem Low.G_norm (hv : Low 2 v) (ha : Averages A d) (hb : Mixer B Δ K) :
    ‖G (profile A B) Δ (N*d) v‖ ≤ 20*K*(N*d) * ‖v‖ := by
  let L := G (profile A B) Δ (N*d)
  let C := 20*K*(N*d)
  have hl : L.toLinearMap.IsSymmetric := G_symm _ _ _
  have hp : ∀ u, 0 ≤ expval L u := G_nn ha hb
  have hc : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) hb.positive.le)
    (zero_le_one.trans ha.scale)
  have h0 := (hv.mono (show (2:ℝ) ≤ 4 by norm_num)).energy ha hb
  have h1 := ((hv.G_apply (profile A B) Δ (N*d)).mono
    (show (2:ℝ)+2 ≤ 4 by norm_num)).energy ha hb
  have hx := Ward.form_cauchy hl hp v (L v)
  rw [show (⟪L v,L v⟫_ℂ).re = ‖L v‖^2 from
    (@norm_sq_eq_re_inner ℂ (Space N) _ _ _ (L v)).symm] at hx
  have he : ‖L v‖^2 ≤ Real.sqrt (C*‖L v‖^2) * Real.sqrt (C*‖v‖^2) :=
    hx.trans (mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h0)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul hc,Real.sqrt_mul hc,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _),mul_mul_mul_comm,←sq,Real.sq_sqrt hc] at he
  change ‖L v‖ ≤ C * ‖v‖
  rcases (norm_nonneg (L v)).eq_or_lt with h | h
  · rw [← h]; positivity
  · apply le_of_mul_le_mul_left _ h
    linarith only [he]

def growth (K : ℝ) := 3 + 22 * K * rate K

theorem growth_lo (hb : Mixer B Δ K) : 1 ≤ growth K := by
  rw [growth]
  have hp := hb.positive
  have hr : 0 ≤ rate K := sq_nonneg _
  linarith only [mul_nonneg hp.le hr]

theorem Low.flow_M (hv : Low 2 v) (ha : Averages A d) (hb : Mixer B Δ K) (t : ℝ) :
    ‖M N (N*d) (flow (profile A B) Δ t v)‖ ≤
      growth K * (N*d) * ‖v‖ * (1+|t|)^2 := by
  have hm := hv.M_norm (zero_le_one.trans ha.scale) (by norm_num)
  have hk := hb.positive
  have hf := zero_le_one.trans ha.scale
  have hr : 0 ≤ rate K := sq_nonneg _
  have h1 : speed (profile A B) Δ (N*d) K v ≤ 22*K*(N*d)*‖v‖ := by
    rw [speed]
    linarith only [hv.G_norm ha hb,mul_le_mul_of_nonneg_right ha.scale
      (mul_nonneg hk.le (norm_nonneg v))]
  have h2 : ‖M N (N*d) v‖ ≤ 3*(N*d)*‖v‖ := by
    linarith only [hm,mul_le_mul_of_nonneg_right ha.scale (norm_nonneg v)]
  refine (M_growth ha hb v t).trans ?_
  rw [sq,←mul_assoc _ (1+|t|) (1+|t|)]
  apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ 1+|t|)
  rw [growth]
  linarith only [h2,mul_le_mul_of_nonneg_right h1 (mul_nonneg hr (abs_nonneg t)),
    show 0 ≤ K * rate K * (N*d) * ‖v‖ by positivity,
    show 0 ≤ (N*d)*‖v‖*|t| by positivity]

theorem polarized_M (ha : Averages A d) (hb : Mixer B Δ K) (t : ℝ) :
    ‖M N (N*d) (flow (profile A B) Δ t (plusX N))‖ ≤
      growth K * (N*d) * (1+|t|)^2 := by
  simpa only [plusX_norm,mul_one] using
    ((low_plus N).mono (by norm_num : (0:ℝ) ≤ 2)).flow_M ha hb t

theorem polarized_MG (ha : Averages A d) (hb : Mixer B Δ K) (t : ℝ) :
    ‖M N (N*d) (G (profile A B) Δ (N*d) (flow (profile A B) Δ t (plusX N)))‖ ≤
      20*K*growth K * (N*d)^2 * (1+|t|)^2 := by
  have hv := ((low_plus N).mono (by norm_num : (0:ℝ) ≤ 2)).G_norm ha hb
  rw [plusX_norm,mul_one] at hv
  have hl := (low_plus N).G_apply (profile A B) Δ (N*d)
  rw [zero_add] at hl
  rw [flow_G]
  refine (hl.flow_M ha hb t).trans ?_
  have hm := mul_nonneg (zero_le_one.trans (growth_lo hb)) (zero_le_one.trans ha.scale)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hm)
    (sq_nonneg _)).trans_eq (by ring)

end Squeezing.Radius

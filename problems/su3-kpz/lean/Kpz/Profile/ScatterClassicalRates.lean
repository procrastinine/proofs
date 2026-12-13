import Kpz.Profile.ScatterClassicalExpectation
import Kpz.Profile.ScatterClassicalLimit

/-!
# Error bounds for every classical cutoff

For each admissible charge the comparison has a power rate for all
real scales greater than or equal to one and all cutoffs below a
quarter. The two estimates use the same spatial and temporal weight.
-/

noncomputable section
open Real Matrix MeasureTheory Set Filter
open scoped Topology

namespace Kpz.Profile
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open Scatter.Cell Kpz.CurrentBound

private lemma extend_bound {Φ : ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    {V : ℝ → Prop} {K C b c : ℝ} {m : ℕ}
    (hc : 0 < c) (hcb : c ≤ b) (hK : 0 ≤ K) (hC : 0 < C)
    (hF : ∀ N, V N → 1 ≤ N → ∀ x t, |F N x t| ≤ K * (1+|x|+|t|)^12 * N^12)
    (hΦ : ∀ x t, |Φ x t| ≤ K * (1+|x|+|t|)^12)
    (h : ∀ᶠ N in atTop, ∀ x t, |F N x t - Φ x t| ≤ C * (1+|x|+|t|)^m * N^(-b)) :
    ∃ D : ℝ, 0 < D ∧ ∀ N, V N → 1 ≤ N → ∀ x t,
      |F N x t - Φ x t| ≤ D * (1+|x|+|t|)^(m+12) * N^(-c) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  let L := max 1 R
  have hl : 1 ≤ L := le_max_left _ _
  have hl' : 0 < L := zero_lt_one.trans_le hl
  refine ⟨C + 2*K*L^12*L^c,by positivity,fun N hV hn x t => ?_⟩
  let T := 1+|x|+|t|
  have hT : 1 ≤ T := by unfold T; linarith [abs_nonneg x,abs_nonneg t]
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hn' : 0 < N := zero_lt_one.trans_le hn
  rcases le_total R N with hr | hr
  · refine (hR N hr x t).trans ?_
    exact mul_le_mul (mul_le_mul (le_add_of_nonneg_right (by positivity))
      (pow_le_pow_right₀ hT (by omega)) (by positivity) (by positivity))
      (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hcb)) (by positivity) (by positivity)
  · have hlN : N ≤ L := hr.trans (le_max_right _ _)
    have h1 : |F N x t| ≤ K * T^(m+12) * L^12 := by
      refine (hF N hV hn x t).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (by omega)) hK)
        (pow_le_pow_left₀ hn'.le hlN _) (by positivity) (by positivity)
    have h2 : |Φ x t| ≤ K * T^(m+12) * L^12 := by
      refine (hΦ x t).trans ?_
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (show 12 ≤ m+12 by omega)) hK).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
    rw [Real.rpow_neg hn'.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hn' c)]
    calc
      _ ≤ (K*T^(m+12)*L^12 + K*T^(m+12)*L^12)*L^c :=
        mul_le_mul ((abs_sub _ _).trans (add_le_add h1 h2))
          (Real.rpow_le_rpow hn'.le hlN hc.le) (by positivity) (by positivity)
      _ = (2*K*L^12*L^c)*T^(m+12) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity)

variable {d : ℕ} [NeZero d] {q Q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

lemma phaseMean_bound (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {N : ℝ} (hn : 1 ≤ N) (x t : ℝ) :
    |phaseMean q N x t| ≤ 3 * (1+|x|+|t|)^12 * N^12 := by
  have hn' : 0 < N := zero_lt_one.trans_le hn
  let T := 1+|x|+|t|
  have hT : 1 ≤ T := by unfold T; linarith [abs_nonneg x,abs_nonneg t]
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hx : x^2 ≤ T^12 := by
    rw [←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg x) (show |x| ≤ T by unfold T; linarith [abs_nonneg t]) _).trans
      (pow_le_pow_right₀ hT (by decide))
  have hy : t^2 ≤ T^12 := by
    rw [←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg t) (show |t| ≤ T by unfold T; linarith [abs_nonneg x]) _).trans
      (pow_le_pow_right₀ hT (by decide))
  rw [phaseMean,abs_div,abs_of_pos (sq_pos_of_pos hn'),← Real.norm_eq_abs]
  calc
    _ ≤ (2*(x*N^2)^2 + (t*N^3)^2) / N^2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      exact (norm_integral_le_of_norm_le (integrable_const _) (phase_quotient_bound hd hH h0 ht
        (x*N^2) (t*N^3))).trans_eq (by simp)
    _ = 2*(x^2*N^2) + t^2*N^4 := by field_simp
    _ ≤ 2*(T^12*N^12) + T^12*N^12 := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hx
        (pow_le_pow_right₀ hn (by decide)) (by positivity) (by positivity)) (by norm_num))
          (mul_le_mul hy (pow_le_pow_right₀ hn (by decide)) (by positivity) (by positivity))
    _ = _ := by change _ = 3*T^12*N^12; ring

lemma scaled_phase_bound (hi : Integrable G) (x t : ℝ) :
    |(|x|+scaledGamma G t x)/2| ≤ (1 + (∫ p, |G p|)/π) * (1+|x|+|t|)^12 := by
  let T := 1+|x|+|t|
  let H := (∫ p, |G p|)/π
  have hT : 1 ≤ T := by unfold T; linarith [abs_nonneg x,abs_nonneg t]
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hH : 0 ≤ H := (abs_nonneg _).trans (gamma_bound hi 0)
  have hx : |x| ≤ T^12 := by
    have hp : T^1 ≤ T^12 := pow_le_pow_right₀ hT (by decide)
    rw [pow_one] at hp
    exact le_trans (by unfold T; linarith [abs_nonneg t]) hp
  have ht : |t|^(2/3:ℝ) ≤ T^12 := by
    have ht' : |t| ≤ T := by unfold T; linarith [abs_nonneg x]
    rw [←Real.rpow_natCast]
    exact (Real.rpow_le_rpow (abs_nonneg _) ht' (by norm_num : 0 ≤ (2/3:ℝ))).trans
      (Real.rpow_le_rpow_of_exponent_le hT (by norm_num))
  have hγ : |scaledGamma G t x| ≤ T^12 * H := by
    rw [scaledGamma,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul ht (gamma_bound hi _) (abs_nonneg _) (by positivity)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply div_le_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr
  refine (abs_add_le _ _).trans ?_
  rw [abs_abs]
  change _ ≤ (1+H)*T^12*2
  nlinarith [mul_nonneg hH (show 0 ≤ T^12 by positivity),show 0 ≤ T^12 by positivity]


/-- The classical approximation and the real quantum scales have a
common power rate for all admissible cutoffs. -/
theorem StrongLimit.classical_rates [NeZero (d-1)] (hg : StrongLimit q G)
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hQ : Qᴴ = Q) (hQt : trace Q = 0) (hQc : chi Q = 1) (C : Cutoff) :
    ∃ (m : ℕ) (c D : ℝ), 0 < c ∧ 0 < D ∧
      (∀ N : ℝ, 1 ≤ N → ∀ x t,
        |phaseMean q N x t - (|x|+scaledGamma G t x)/2| ≤
          D*(1+|x|+|t|)^m*N^(-c)) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1/4 → ∀ x t,
        |classicalPhase Q C ε x t - (|x|+scaledGamma G t x)/2| ≤
          D*(1+|x|+|t|)^m*ε^c) := by
  obtain ⟨m,b,A,hb,hA,hphys,hclas⟩ := hg.classical_phase_normal hd hH h0 ht hQ hQt hQc C
  let c := min b (1/4)
  have hc : 0 < c := by unfold c; positivity
  let B := (uniform_bounds C (NeZero.one_le : 1 ≤ d)).choose
  have hu : UniformBounds C d B := (uniform_bounds C (NeZero.one_le : 1 ≤ d)).choose_spec
  let H := 1 + (∫ p, |G p|)/π
  let K := max 3 (max H (expectationBound Q B))
  have h3 : 3 ≤ K := le_max_left _ _
  have hK : 0 ≤ K := by linarith
  let Φ := fun x t => (|x|+scaledGamma G t x)/2
  have hΦ : ∀ x t, |Φ x t| ≤ K*(1+|x|+|t|)^12 := by
    intro x t
    exact (scaled_phase_bound (hg.integrable hd hH h0 ht) x t).trans
      (mul_le_mul_of_nonneg_right ((le_max_left H _).trans (le_max_right _ _)) (by positivity))
  have hp : ∀ N : ℝ, True → 1 ≤ N → ∀ x t,
      |phaseMean q N x t| ≤ K*(1+|x|+|t|)^12*N^12 := by
    intro N _ hn x t
    exact (phaseMean_bound hd hH h0 ht hn x t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity)) (by positivity))
  let F := fun N : ℝ => classicalPhase Q C N⁻¹
  have hF : ∀ N : ℝ, N⁻¹ < 1/4 → 1 ≤ N → ∀ x t,
      |F N x t| ≤ K*(1+|x|+|t|)^12*N^12 := by
    intro N hN hn x t
    have he : 0 < N⁻¹ := by positivity
    refine ((classical_window hu he hN).classical_bound Q x t).trans ?_
    rw [div_inv_eq_mul,mul_pow,←mul_assoc]
    have heK : expectationBound Q B ≤ K := (le_max_right H _).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right heK (by positivity)) (by positivity)
  have hF' : ∀ᶠ N in atTop, ∀ x t, |F N x t - Φ x t| ≤ A*(1+|x|+|t|)^m*N^(-(1/4:ℝ)) := by
    filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually hclas,eventually_gt_atTop 0] with N h hN x t
    simpa only [F,Φ,Real.inv_rpow hN.le,Real.rpow_neg hN.le] using h x t
  obtain ⟨D,hD,hd'⟩ := extend_bound hc (min_le_left _ _) hK hA hp hΦ hphys
  obtain ⟨E,hE,he'⟩ := extend_bound hc (min_le_right _ _) hK hA hF hΦ hF'
  refine ⟨m+12,c,max D E,hc,lt_max_of_lt_left hD,?_,?_⟩
  · intro N hn x t
    exact (hd' N trivial hn x t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left D E) (by positivity))
        (by positivity))
  · intro ε he he1 x t
    have hi : 1 ≤ ε⁻¹ := (one_le_inv₀ he).mpr (by linarith)
    have h := he' ε⁻¹ (by simpa only [inv_inv] using he1) hi x t
    simp only [F,Φ,inv_inv,Real.inv_rpow he.le,Real.rpow_neg he.le] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right D E) (by positivity)) (by positivity))

end Kpz.Profile

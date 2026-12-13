module

public import Kpz.Profile.WaveMomentumSmoothing

/-!
# Summation of the weak source estimate

The strip derivative and the strip average require different powers
of the radius. Combining them before summing is convenient. At the
radius R chosen by R²√K = e, both the outer and inner contributions
are bounded by constants times e^(1/4) K^(1/8).
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {e K R A d M : ℝ}

private lemma source_power (hk : 0 < K) (hr : 0 < R) (hm : R*√K ≤ 1) :
    K*(R+R^2) ≤ (√K+1)*(R*√K) := by
  calc
    _ = √K*(R*√K) + (R*√K)^2 := by
      rw [mul_pow,sq_sqrt hk.le,← mul_assoc,mul_right_comm,mul_self_sqrt hk.le]
      ring
    _ ≤ _ := by nlinarith only [mul_le_of_le_one_right (show 0 ≤ R*√K by positivity) hm]

private lemma source_log (hd : 0 < d) (hk : 0 < K) (hr : 0 < R) (hm : R*√K ≤ 1) :
    K*(R+R^2)*log (2*d/(R*√K)) ≤ (√K+1)*(2*√(2*d))*√(R*√K) := by
  have hu : 0 < R*√K := by positivity
  have hp : 0 < 2*d/(R*√K) := by positivity
  have hl : log (2*d/(R*√K)) ≤ 2 * (√(2*d)/√(R*√K)) := by
    have h := log_le_sub_one_of_pos (sqrt_pos_of_pos hp)
    rw [log_sqrt hp.le,sqrt_div (by positivity : 0 ≤ 2*d)] at h
    linarith only [h]
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ K*(R+R^2))).trans ?_
  refine (mul_le_mul_of_nonneg_right (source_power hk hr hm) (by positivity)).trans_eq ?_
  field_simp
  exact (sq_sqrt (by positivity : 0 ≤ √K*R)).symm

private lemma sqrt_dyadic (hk : 0 < K) (hr : 0 < R) (n : ℕ) :
    √(R*(1/2)^n*√K) ≤ √(R*√K) * (3/4)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show R*(1/2:ℝ)^(n+1)*√K = (R*(1/2)^n*√K)*(1/2) by ring,
      Real.sqrt_mul (by positivity),pow_succ (3/4:ℝ),←mul_assoc]
    exact mul_le_mul ih (Real.sqrt_le_iff.mpr (by norm_num)) (by positivity) (by positivity)

lemma source_sum (hd : 0 < d) (hk : 0 < K) (hr : 0 < R)
    (hm : R*√K ≤ 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, let S := R*(1/2)^n
      K*(S+S^2)*log (2*d/(S*√K))) ≤
        (√K+1)*(8*√(2*d))*√(R*√K) := by
  let C := (√K+1)*(2*√(2*d))*√(R*√K)
  have h (n : ℕ) :
      let S := R*(1/2)^n
      K*(S+S^2)*log (2*d/(S*√K)) ≤ C*(3/4)^n := by
    intro S
    have hs : 0 < S := by dsimp [S]; positivity
    have hb : S ≤ R := mul_le_of_le_one_right hr.le
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    refine (source_log hd hk hs ((mul_le_mul_of_nonneg_right hb (by positivity)).trans hm)).trans ?_
    unfold C
    rw [mul_assoc _ (√(R*√K))]
    exact mul_le_mul_of_nonneg_left (sqrt_dyadic hk hr n) (by positivity)
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_left C
  apply (Finset.sum_le_sum (fun n _ => h n)).trans
  apply (hg.summable.sum_le_tsum _ (fun _ _ => by unfold C; positivity)).trans_eq
  rw [hg.tsum_eq]
  unfold C
  ring

lemma source_radius (he : 0 < e) (hk : 0 < K) (h : e*√K ≤ 1/16) :
    ∃ R : ℝ, 0 < R ∧ 4*e ≤ R ∧ 2*R*√K ≤ 1 ∧ R^2*√K = e ∧
      √(R*√K) = e^(1/4:ℝ)*K^(1/8:ℝ) := by
  let R := √(e/√K)
  have hR : 0 < R := by unfold R; positivity
  have hr : R^2*√K = e := by
    rw [show R^2 = e/√K by exact sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  have hs : R*√K = √(e*√K) := by
    rw [← Real.sqrt_sq (show 0 ≤ R*√K by positivity), mul_pow,← hr]
    ring_nf
  have hu : R*√K ≤ 1/4 := by rw [hs]; exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  refine ⟨R,hR,?_,by linarith only [hu],hr,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hu hR.le,hr]
  rw [hs,Real.sqrt_mul he.le,Real.sqrt_mul (sqrt_nonneg _)]
  simp only [Real.sqrt_eq_rpow,← Real.rpow_mul he.le,← Real.rpow_mul hk.le]
  norm_num

lemma source_outer (hk : 0 < K) (hr : 0 < R) (he : R^2*√K = e) (hm : R*√K ≤ 1) :
    e^2/R^2 + e^2/R^3 ≤ (√K+1)*√(R*√K) := by
  have h : R*√K ≤ √(R*√K) := (Real.le_sqrt (by positivity) (by positivity)).mpr
    (by rw [sq]; exact mul_le_of_le_one_right (by positivity) hm)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  apply le_trans _ (source_power hk hr hm)
  rw [← he,mul_pow,sq_sqrt hk.le]
  apply le_of_eq
  field_simp
  ring

end Kpz.Profile.UniformColour.Certificate.Clock.Data

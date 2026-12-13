module

public import Quench.Potts.Marks.Weights
public import Quench.Potts.Rectangles.ThinRanks

/-!
# Transfer weights for levels in an extensive energy interval

The cubic estimate is needed only on a small fixed interval of
microscopic energies. A fixed fraction of a circumference of evolution
therefore preserves every level with bounded scaled energy. Zero
transfer powers are allowed at an unrestricted energy endpoint.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Real Cubic SpinTorus

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n t : ℕ} {l K d : ℝ} {P : Bulk l} (D : Calibrated C P)

/-- Small fixed slope for the usable interval of microscopic gaps. -/
def slope := min 1 (min (radius 0 / (2*π)) (1 / ((1+3*bound 0)*(2*π))))

theorem slope_pos : 0 < slope := by
  have := radius_pos 0
  have := bound_pos 0
  unfold slope
  positivity

theorem slope_le : slope ≤ 1 := min_le_left _ _

theorem slope_radius : 2*π*slope ≤ radius 0 := by
  have h : slope ≤ radius 0 / (2*π) := (min_le_right _ _).trans (min_le_left _ _)
  exact (mul_comm _ _).le.trans ((le_div_iff₀ (by positivity)).mp h)

theorem slope_coeff : (1+3*bound 0)*(2*π) ≤ 1/slope := by
  have := bound_pos 0
  have h : slope ≤ 1 / ((1+3*bound 0)*(2*π)) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ slope_pos,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp h

include D

theorem log_floor (L : RowLine C (finRotate n)) (hn : 0 < n)
    (hd : 1/(n:ℝ) ≤ d) (hr : d ≤ radius 0)
    (he : L.gap (ringVacuum C n) l ≤ d) :
    0 < ‖L.bare P (1/2)‖^2 ∧ -(1+3*bound 0)*d ≤ log (‖L.bare P (1/2)‖^2) := by
  let Ω := ringVacuum C n
  have hm : 0 < d := (by positivity : 0 < 1/(n:ℝ)).trans_le hd
  obtain ⟨hp,h⟩ := D.dispersion L Ω hn hd hr (Or.inl he)
  rw [← L.square_bare Ω P D.ang D.acute]
  have hv : 0 < ‖Ω.line.bare P (1/2)‖^2 := by
    rw [← vacuum_bare Ω P D.ang D.acute]
    exact growth_pos D n
  refine ⟨mul_pos hp hv,?_⟩
  rw [Real.log_mul hp.ne' hv.ne']
  have h₁ := (abs_le.mp (D.vacuum_centre Ω hn (hd.trans hr))).1
  have h₂ := (D.vacuum_rate Ω hn).1
  have h₃ := (abs_le.mp h).2
  rw [RowLine.distance] at h₃
  have hu : d ≤ 1 := by
    refine hr.trans ?_
    rw [radius,one_div]
    exact inv_le_one_of_one_le₀ (by
      have ht := one_le_exp_iff.mpr (by positivity : 0 ≤ π*((0:ℝ)+21))
      linarith)
  have h₄ : d^3 ≤ d := pow_le_of_le_one hm.le hu (by decide)
  have h₅ := (pow_le_pow_left₀ (by positivity) hd 3).trans h₄
  have hb := bound_pos 0
  change L.gap Ω l ≤ d at he
  linarith [mul_le_mul_of_nonneg_left h₄ hb.le,mul_le_mul_of_nonneg_left h₅ hb.le]

variable (S : RowSpectrum C n)

theorem base_lower (hK : 1 ≤ K) (hk : K ≤ slope*n)
    {i : Fin n → C} (hi : i ∈ S.below l K) :
    0 < S.base P i ∧ -(K / (slope*n)) ≤ log (S.base P i) := by
  have hp := slope_pos
  have hk' := zero_lt_one.trans_le hK
  have hn := pos_of_mul_pos_right (hk'.trans_le hk) hp.le
  have hpn := Nat.cast_pos.mp hn
  let d := 2*π*K/n
  have hd : 1/(n:ℝ) ≤ d := div_le_div_of_nonneg_right
    (one_le_mul_of_one_le_of_one_le (by linarith [pi_gt_three]) hK) hn.le
  have hr : d ≤ radius 0 := by
    rw [show d = _ from rfl, div_le_iff₀ hn]
    refine (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2*π)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right slope_radius hn.le
  have he : (S.line i).gap (ringVacuum C n) l ≤ d := by
    have ht := S.mem_below.mp hi
    rw [conformalEnergy,div_le_iff₀ (by positivity),mul_comm (n:ℝ),mul_comm K] at ht
    exact (le_div_iff₀ hn).mpr ht
  obtain ⟨h,h₁⟩ := log_floor D (S.line i) hpn hd hr he
  refine ⟨h,le_trans ?_ h₁⟩
  rw [neg_mul,neg_le_neg_iff]
  calc
    _ = (1+3*bound 0)*(2*π) * (K/n) := by unfold d;ring
    _ ≤ (1/slope) * (K/n) := mul_le_mul_of_nonneg_right slope_coeff (by positivity)
    _ = _ := by ring

theorem base_power (hK : 1 ≤ K) (hd : 0 ≤ d) (hk : t = 0 ∨ K ≤ slope*n)
    (ht : t*K ≤ d * (slope*n)) {i : Fin n → C} (hi : i ∈ S.below l K) :
    exp (-d) ≤ S.base P i ^ t := by
  rcases hk with rfl|hk
  · rw [pow_zero]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr hd)
  obtain ⟨hp,h⟩ := S.base_lower D hK hk hi
  rw [← Real.log_le_log_iff (exp_pos _) (pow_pos hp _),log_exp,log_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  rw [mul_neg,neg_le_neg_iff,← mul_div_assoc,div_le_iff₀
    ((zero_lt_one.trans_le hK).trans_le hk)]
  exact ht

end Quench.Potts.RowSpectrum

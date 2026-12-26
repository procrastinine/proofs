import Kpz.ThermalPressure.Onset

/-!
# A separation of time scales from concavity

The susceptibility is the decreasing, positive derivative of the
speed along the antiferromagnetic ray. A useful way to compare the
onset time with the inverse temperature is to take the reciprocal
cube root of the speed. Its derivative is integrable at infinity and
decreasing in absolute value, so the onset scale grows faster than
the inverse temperature.
-/

noncomputable section

open MeasureTheory Filter Set Kpz.LaxFamily Kpz.Profile Kpz.Profile.Scatter Kpz.ThermalTransport
open Kpz.ThermalHierarchy Kpz.Yangian Kpz.ThermalDefect.Slots.Rectangular
open Kpz.ThermalTransport.SumRule Matrix
open scoped Topology

namespace Kpz.ThermalPressure.Kernel.Onset

variable {n d p m : ℕ} [NeZero d] [NeZero p] [NeZero m] {S : Kpz.LaxFamily.Setting n d}
    (hS : IsDefiningSU S) {site : RowIndex d}
    (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
    (hc : Periodic.width (axis 0) + 1 ≤ m) {v : Fin n → ℝ} (hv : v ≠ 0)
    {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}

theorem susceptibility_decreases : StrictAnti (spaceFactor hS D) := by
  obtain ⟨w,hw,-⟩ := normal hS
  let Q := chain hS D
  let H := Q.statics w (site_act hS D hw)
  have he : axis 0 ≠ 0 := by simp [axis]
  intro a b hab
  have hh := (H.potential.ray_strict he).strictMonoOn_deriv
    (fun t _ => H.potential.ray_diff _ t) (mem_univ a) (mem_univ b) hab
  rw [← direction_ray,← direction_ray,H.exchange,H.exchange,smul_axis,smul_axis] at hh
  have hu : Q.susceptibility w (Finsupp.single 0 b) < Q.susceptibility w (Finsupp.single 0 a) := by
    by_contra! hh₁
    exact hh.not_ge (mul_le_mul_of_nonpos_left hh₁ (div_neg_of_neg_of_pos (by norm_num) H.casimir).le)
  change (chain hS D).susceptibility w (Finsupp.single 0 b) <
    (chain hS D).susceptibility w (Finsupp.single 0 a) at hu
  rw [susceptibility_factor hS D hw,susceptibility_factor hS D hw] at hu
  exact lt_of_mul_lt_mul_left hu (spin_pos d hw).le

lemma increasing : StrictMono (timeSpeed hS D) :=
  strictMono_of_hasDerivAt_pos (timeSpeed_deriv hS D) (spaceFactor_pos hS D)

lemma speed_pos {b : ℝ} (hb : 0 < b) : 0 < timeSpeed hS D b :=
  (timeSpeed_zero hS D).symm.trans_lt (increasing hS D hb)

def reciprocal (b : ℝ) := timeSpeed hS D b^(-(1/3):ℝ)

def rate (b : ℝ) := spaceFactor hS D b / timeSpeed hS D b^(4/3:ℝ)

lemma rate_pos {b : ℝ} (hb : 0 < b) : 0 < rate hS D b :=
  div_pos (spaceFactor_pos hS D _) (Real.rpow_pos_of_pos (speed_pos hS D hb) _)

lemma rate_decreases {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : rate hS D b ≤ rate hS D a := by
  exact div_le_div₀ (spaceFactor_pos hS D a).le ((susceptibility_decreases hS D).antitone hab)
    (Real.rpow_pos_of_pos (speed_pos hS D ha) _)
    (Real.rpow_le_rpow (speed_pos hS D ha).le ((increasing hS D).monotone hab) (by norm_num))

lemma reciprocal_deriv {b : ℝ} (hb : 0 < b) :
    HasDerivAt (reciprocal hS D) (-(rate hS D b)/3) b := by
  refine ((timeSpeed_deriv hS D b).rpow_const (p:=-(1/3:ℝ))
    (Or.inl (speed_pos hS D hb).ne')).congr_deriv ?_
  rw [show (-(1/3):ℝ)-1 = -(4/3) by norm_num, Real.rpow_neg (speed_pos hS D hb).le,rate]
  ring

lemma rate_half {b : ℝ} (hb : 0 < b) :
    b * rate hS D b ≤ 6*(reciprocal hS D (b/2) - reciprocal hS D b) := by
  have hp (x : ℝ) (hx : x ∈ Icc (b/2) b) := reciprocal_deriv hS D
    ((half_pos hb).trans_le hx.1)
  have hc : ContinuousOn (reciprocal hS D) (Icc (b/2) b) :=
    fun x hx => (hp x hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope (reciprocal hS D)
    (fun t => -(rate hS D t)/3) (half_lt_self hb) hc
    (fun x hx => hp x (Ioo_subset_Icc_self hx))
  rw [eq_div_iff (by linarith : b-b/2 ≠ 0)] at h
  have hu := rate_decreases hS D ((half_pos hb).trans hx.1) hx.2.le
  nlinarith [mul_le_mul_of_nonneg_left hu hb.le]

lemma rate_vanish :
    Tendsto (fun b => b * rate hS D b) atTop (𝓝 0) := by
  let F (b : ℝ) := reciprocal hS D (max b 1)
  have hm : Antitone F := fun _ _ hab =>
    Real.rpow_le_rpow_of_nonpos (speed_pos hS D (lt_max_of_lt_right one_pos))
      ((increasing hS D).monotone (max_le_max hab le_rfl)) (by norm_num)
  have hb : BddBelow (range F) := by
    refine ⟨0,?_⟩
    rintro _ ⟨b,rfl⟩
    exact Real.rpow_nonneg (speed_pos hS D (lt_max_of_lt_right one_pos)).le _
  have hl : Tendsto (reciprocal hS D) atTop (𝓝 (⨅ b, F b)) := by
    refine (tendsto_atTop_ciInf hm hb).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with b h
    dsimp [F]
    rw [max_eq_left h]
  have hh : Tendsto (fun b : ℝ => b/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hu := (((hl.comp hh).sub hl).const_mul 6)
  rw [sub_self,mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with b h
    exact (mul_pos h (rate_pos hS D h)).le
  filter_upwards [eventually_gt_atTop 0] with b h
  exact rate_half hS D h

def factor (v : Fin n → ℝ) (Γ : ℝ → ℝ) :=
  budget (chain hS D) v / (spinVariance d v * (2*Γ 0))

include hv in
lemma factor_pos (hΓ : 0 < Γ 0) : 0 < factor hS D v Γ :=
  div_pos (budget_pos _ _) (mul_pos (spin_pos d hv) (by positivity))

include hv in
lemma time_pos (hΓ : 0 < Γ 0) {b : ℝ} (hb : b ≠ 0) : 0 < timescale hS D v Γ b :=
  scale_pos (abs_pos.mpr hb) (amplitude_pos hS D hΓ b) (expense_pos hS D hv b)

lemma mean_speed (b : ℝ) : |timeSpeed hS D b| = |b| * timeMean hS D b := by
  rcases eq_or_ne b 0 with rfl|hb
  · simp [timeSpeed_zero]
  rw [← abs_of_pos (timeMean_pos hS D b),← abs_mul,timeMean_speed hS D hb]
  congr 1
  field_simp

include hv in
lemma time_ratio (hΓ : 0 < Γ 0) {b : ℝ} (hb : b ≠ 0) :
    |b| / timescale hS D v Γ b =
      (factor hS D v Γ * (|b| * (spaceFactor hS D b/|timeSpeed hS D b|^(4/3:ℝ))))^(3/2:ℝ) := by
  have hp := abs_pos.mpr hb
  have hs := spaceFactor_pos hS D b
  have hm := timeMean_pos hS D b
  have ha := amplitude_pos hS D hΓ b
  have hj := expense_pos hS D hv b
  have hq := spin_pos d hv
  have hd := budget_pos (chain hS D) v
  rw [mean_speed,Real.mul_rpow hp.le hm.le,timescale,SumRule.scale]
  conv_lhs =>
    lhs
    rw [← Real.rpow_one |b|,show (1:ℝ) = 2/3*(3/2) by norm_num,Real.rpow_mul hp.le]
  rw [← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  rw [amplitude,profileScale,div_pow,← Real.rpow_mul_natCast hm.le,
    show (2/3:ℝ)*(↑(2:ℕ))=4/3 by norm_num,expense,factor]
  have he : |b|^(2/3:ℝ)*|b|^(4/3:ℝ) = |b|^2 := by
    rw [← Real.rpow_add hp,show (2/3:ℝ)+4/3=2 by norm_num,Real.rpow_two]
  field_simp
  nlinarith

include hv in
theorem separated (hΓ : 0 < Γ 0) :
    Tendsto (fun b => |b| / timescale hS D v Γ b) atTop (𝓝 0) := by
  have h := ((rate_vanish hS D).const_mul (factor hS D v Γ)).rpow_const
    (p := (3/2:ℝ)) (Or.inr (by norm_num))
  rw [mul_zero,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  rw [time_ratio hS D hv hΓ hb.ne',abs_of_pos hb,abs_of_pos (speed_pos hS D hb),rate]

end Kpz.ThermalPressure.Kernel.Onset

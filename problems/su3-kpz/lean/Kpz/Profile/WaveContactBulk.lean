module

public import Kpz.Profile.WaveContactLength
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Kpz.Profile.WaveContactInterval

/-!
# Splitting a phase path before the strip edge

The logarithm of the width and the reciprocal distance to the
edge describe two different sources of variation. A square moment
of the argument controls the first part of the path. On the last
part the ratio alone controls the remaining increments, with no
additional width logarithm.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Finset
open scoped Topology

namespace Kpz.Profile.Cut.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K T b : ℝ} {H : Ω → ℝ → ℝ}


open Real

variable {L δ : ℝ}

def LocalChord (μ : Measure Ω) (H : Ω → ℝ → ℝ) (K L δ : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x < y → y < 1 → y-x ≤ δ →
    ChordBound μ H (K*(L*(y-x)^2 + ratio x y^2)) x y

/-- A bound for the length of the lifted argument before the last interval. -/
def lengthAt (L t : ℝ) := √L*t - log (1-t)/2

lemma ratio_half_log {x y : ℝ} (hxy : x < y) (hy : y < 1) :
    ratio x y ≤ 1/2 * (log (1-x) - log (1-y)) := by
  have h₀ : 0 < 2-x-y := by linarith
  have h₁ : ratio x y < 1 := (div_lt_one h₀).mpr (by linarith)
  have h₂ := Real.sum_range_le_log_div (ratio_pos hxy hy).le h₁ 1
  have h₃ : (1 + ratio x y)/(1 - ratio x y) = (1-x)/(1-y) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    unfold ratio
    field_simp
    ring
  rw [h₃,Real.log_div (by linarith) (by linarith)] at h₂
  simpa using h₂

@[simp] lemma lengthAt_zero (L : ℝ) : lengthAt L 0 = 0 := by
  simp [lengthAt]

lemma lengthAt_incr (L : ℝ) {x y : ℝ} (hxy : x < y) (hy : y < 1) :
    √L*(y-x)+ratio x y ≤ lengthAt L y-lengthAt L x := by
  unfold lengthAt
  linarith [ratio_half_log hxy hy]

lemma lengthAt_strict (L : ℝ) (hT : T < 1) : StrictMonoOn (lengthAt L) (Icc 0 T) := by
  intro x _ y hy hxy
  have h := hy.2.trans_lt hT
  exact sub_pos.mp ((add_pos_of_nonneg_of_pos
    (mul_nonneg (sqrt_nonneg L) (sub_nonneg.mpr hxy.le)) (ratio_pos hxy h)).trans_le
    (lengthAt_incr L hxy h))

lemma lengthAt_sq (hL : 0 ≤ L) {x y : ℝ} (hxy : x < y) (hy : y < 1) :
    L*(y-x)^2 + ratio x y^2 ≤ (lengthAt L y-lengthAt L x)^2 := by
  have hp : 0 ≤ √L*(y-x) := mul_nonneg (sqrt_nonneg L) (sub_nonneg.mpr hxy.le)
  have hr := (ratio_pos hxy hy).le
  refine le_trans ?_ (pow_le_pow_left₀ (add_nonneg hp hr) (lengthAt_incr L hxy hy) 2)
  rw [add_sq,mul_pow,sq_sqrt hL]
  linarith [mul_nonneg hp hr]

lemma lengthAt_bound (hL : 1 ≤ L) (hd : 0 < δ) (hb : 0 ≤ b)
    (hx : b ≤ 1-min δ (1/(2*√L))) :
    lengthAt L b ^ 2 ≤ 4*(L+log δ^2/12) := by
  have hp : 0 < L := by linarith
  have hr : 0 < √L := by positivity
  have hu : 0 < min δ (1/(2*√L)) := by positivity
  have hb' : b < 1 := by linarith
  have hf : 0 ≤ lengthAt L b := by
    rw [← lengthAt_zero L]
    exact (lengthAt_strict L hb').monotoneOn (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
  have h₀ := Real.log_le_log hu (show min δ (1/(2*√L)) ≤ 1-b by linarith)
  have h₁ : √L*b ≤ √L := mul_le_of_le_one_right hr.le hb'.le
  rcases le_total δ (1/(2*√L)) with h|h
  · rw [min_eq_left h] at h₀
    have ht : lengthAt L b ≤ √L-log δ/2 := sub_le_sub h₁ (by linarith)
    refine (pow_le_pow_left₀ hf ht 2).trans ?_
    nlinarith [sq_sqrt hp.le,sq_nonneg (6*√L+log δ)]
  rw [min_eq_right h,one_div,log_inv,log_mul (by norm_num) hr.ne'] at h₀
  have ht : lengthAt L b ≤ 2*√L := by
    unfold lengthAt
    linarith [log_le_sub_one_of_pos hr,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine (pow_le_pow_left₀ hf ht 2).trans ?_
  rw [mul_pow,sq_sqrt hp.le]
  linarith [sq_nonneg (log δ)]

lemma LocalChord.bulk_square (h : LocalChord μ H K L δ)
    (hK : 0 ≤ K) (hL : 1 ≤ L) (hd : 0 < δ) (hb : 0 ≤ b)
    (hx : b ≤ 1-min δ (1/(2*√L)))
    (hm : Measurable (fun w => H w b)) (hc : ∀ w, ContinuousOn (H w) (Icc 0 b))
    (h0 : ∀ w, H w 0 = 0) :
    Integrable (fun w => H w b^2) μ ∧
      ∫ w, H w b^2 ∂μ ≤ 9/2*K*(L+log δ^2/12) := by
  have hp : 0 < L := by linarith
  have ht : b < 1 := by linarith [show 0 < min δ (1/(2*√L)) by positivity]
  have hu (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ b) (hv : y-x ≤ δ) :
      ChordBound μ H (K*(lengthAt L y-lengthAt L x)^2) x y := by
    obtain ⟨h₁,h₂⟩ := h x y hx hxy (hy.trans_lt ht) hv
    exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left (lengthAt_sq hp.le hxy (hy.trans_lt ht)) hK)⟩
  obtain ⟨hi,hb'⟩ := angle_square hb hd hm hc h0 (lengthAt_strict L ht) hu
  rw [lengthAt_zero,sub_zero] at hb'
  exact ⟨hi,hb'.trans ((mul_le_mul_of_nonneg_left (lengthAt_bound hL hd hb hx)
    (by positivity : 0 ≤ 9/8*K)).trans_eq (by ring))⟩

lemma LocalChord.tail (h : LocalChord μ H K L δ)
    (hK : 0 ≤ K) (hL : 1 ≤ L) (hT' : T < 1) :
    IntervalControl μ H (2*K) (min T (1-min δ (1/(2*√L)))) T := by
  intro x y hx hxy hy
  have hxt := hxy.trans_le hy
  have hx' := (min_le_iff.mp hx).resolve_left hxt.not_ge
  have hd : 1-δ ≤ x := (sub_le_sub_left (min_le_left _ _) 1).trans hx'
  have he : 1-1/(2*√L) ≤ x := (sub_le_sub_left (min_le_right _ _) 1).trans hx'
  have hp : 0 < L := by linarith
  have hr : 1 ≤ √L := Real.one_le_sqrt.mpr hL
  have h₁ : 1/(2*√L) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hx₀ : 0 ≤ x := by linarith
  have hy' := hy.trans_lt hT'
  obtain ⟨hi,hb⟩ := h x y hx₀ hxy hy' (by linarith)
  have ha : √L*(y-x) ≤ ratio x y := by
    rw [ratio,le_div_iff₀ (by linarith : 0 < 2-x-y)]
    have he' := (le_div_iff₀ (by positivity : 0 < 2*√L)).mp
      (show 1-x ≤ 1/(2*√L) by linarith)
    calc
      _ = (y-x)*(√L*(2-x-y)) := by ring
      _ ≤ (y-x)*1 := by
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hxy.le)
        nlinarith [mul_nonneg (sqrt_nonneg L) (sub_nonneg.mpr hxy.le)]
      _ = _ := mul_one _
  have he₂ := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg L) (sub_nonneg.mpr hxy.le)) ha 2
  rw [mul_pow,sq_sqrt hp.le] at he₂
  exact ⟨hi,hb.trans ((mul_le_mul_of_nonneg_left (add_le_add he₂ le_rfl) hK).trans_eq
    (by ring))⟩

end Kpz.Profile.Cut.Angle

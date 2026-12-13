module

public import Squeezing.WaveLocalizationVolume

@[expose] public section

/-!
# Relative variation of a polynomial weight
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset

variable {C d s R σ δ r a u : ℝ}

def slope (r : ℝ) := (3:ℝ)^⌈r⌉₊ + 2*2^r

theorem slope_nonneg (r : ℝ) : 0 ≤ slope r := by unfold slope; positivity

theorem pow_change (hu : 0 < u) (hl : u ≤ 2) (k : ℕ) :
    |u^k - 1| ≤ (3:ℝ)^k * |u-1| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hv : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
    rw [show u^(k+1)-1 = u*(u^k-1)+(u-1) by ring,pow_succ]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos hu]
    linarith only [mul_le_mul hl ih (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2),
      mul_le_mul_of_nonneg_right hv (abs_nonneg (u-1))]

theorem rpow_change (hu : 0 < u) (hr : 0 ≤ r) (hl : u ≤ 2) :
    |u^r-1| ≤ (3:ℝ)^⌈r⌉₊ * |u-1| := by
  apply le_trans _ (pow_change hu hl ⌈r⌉₊)
  rw [←Real.rpow_natCast]
  rcases le_total u 1 with h|h
  · have he := Real.rpow_le_rpow_of_exponent_ge hu h (Nat.le_ceil r)
    have hf := Real.rpow_le_one hu.le h hr
    rw [abs_of_nonpos (sub_nonpos.mpr hf),abs_of_nonpos (sub_nonpos.mpr (he.trans hf))]
    linarith only [he]
  have he := Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil r)
  have hf := Real.one_le_rpow h hr
  rw [abs_of_nonneg (sub_nonneg.mpr hf),abs_of_nonneg (sub_nonneg.mpr (hf.trans he))]
  exact sub_le_sub he le_rfl

theorem relative (hu : 0 < u) (hr : 0 ≤ r) (hδ : δ ≤ 1)
    (ha : 0 < a) (he : |u-1| ≤ a) :
    |u^r-1| ≤ slope r * (a^δ + a^r) := by
  rcases le_total a 1 with h|h
  · have hl : u ≤ 2 := by linarith only [(abs_le.mp he).2,h]
    have hh := Real.rpow_le_rpow_of_exponent_ge ha h hδ
    rw [Real.rpow_one] at hh
    apply (rpow_change hu hr hl).trans
    apply mul_le_mul (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 2*2^r))
      ((he.trans hh).trans (le_add_of_nonneg_right (by positivity))) (abs_nonneg _) (slope_nonneg _)
  have hl : u ≤ 2*a := by linarith only [(abs_le.mp he).2,h]
  have hh := Real.rpow_le_rpow hu.le hl hr
  have hb := Real.one_le_rpow (show 1 ≤ 2*a by linarith only [h]) hr
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ha.le] at hh hb
  apply (abs_sub _ _).trans
  rw [abs_of_pos (Real.rpow_pos_of_pos hu _),abs_one]
  exact le_trans (b:=2*2^r*a^r) (by linarith only [hh,hb])
    (mul_le_mul (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ 3^⌈r⌉₊))
      (le_add_of_nonneg_left (by positivity)) (by positivity) (slope_nonneg _))

variable {ι : Type*} [PseudoMetricSpace ι]

def kernel (s : ℝ) (i j : ι) := (radius 1 j i)^(-s)

theorem kernel_nonneg (s : ℝ) (i j : ι) : 0 ≤ kernel s i j :=
  (Real.rpow_pos_of_pos (radius_pos le_rfl j i) _).le

theorem kernel_symm (s : ℝ) (i j : ι) : kernel s i j = kernel s j i := by
  rw [kernel,kernel,radius_symm]

theorem radius_ratio (x i j : ι) (hR : 1 ≤ R) :
    |radius R x i/radius R x j - 1| ≤ radius 1 j i/radius R x j := by
  have hp := radius_pos hR x j
  have he : dist i j ≤ radius 1 j i := le_max_right _ _
  have hf := radius_dist R x j i
  rw [dist_comm j i] at hf
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  exact abs_le.mpr ⟨by linarith only [hf,he],by linarith only [radius_dist R x i j,he]⟩

theorem ratio_decay (i j : ι) (hu : 0 < u) (s r : ℝ) :
    (radius 1 j i/u)^r * kernel s i j = u^(-r)*kernel (s-r) i j := by
  have hb := radius_pos le_rfl j i
  rw [kernel,kernel,Real.div_rpow hb.le hu.le,Real.rpow_neg hu.le,
    show -(s-r) = r + -s by ring,Real.rpow_add hb]
  ring

/-- The first term is summable in both indices. The second is
square summable in the two indices together. -/
theorem weighted_decay (x i j : ι) (hR : 1 ≤ R) (hr : 0 ≤ r)
    (hδ : 0 < δ) (hu : δ ≤ 1) (hs : 0 ≤ s) (hc : 0 ≤ C)
    (ha : |a| ≤ C*(1+dist i j)^(-s)) :
    |a| * |(radius R x i)^r/(radius R x j)^r-1| ≤
      C*slope r*(R^(-δ)*kernel (s-δ) i j +
        (radius R x j)^(-r)*kernel (s-r) i j) := by
  have hj := radius_pos hR x j
  have hi := radius_pos hR x i
  have hb := radius_pos le_rfl j i
  have he := relative (div_pos hi hj) hr hu (div_pos hb hj) (radius_ratio x i j hR)
  rw [Real.div_rpow hi.le hj.le] at he
  have hK : |a| ≤ C*kernel s i j := by
    apply ha.trans
    apply mul_le_mul_of_nonneg_left _ hc
    exact Real.rpow_le_rpow_of_nonpos hb (max_le (le_add_of_nonneg_right dist_nonneg)
      (le_add_of_nonneg_left zero_le_one)) (neg_nonpos.mpr hs)
  apply (mul_le_mul hK he (abs_nonneg _) (mul_nonneg hc (kernel_nonneg _ _ _))).trans
  rw [show ∀ b c d e : ℝ, C*b*(c*(d+e)) = C*c*(d*b+e*b) by intros; ring,
    ratio_decay _ _ hj,ratio_decay _ _ hj]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc (slope_nonneg _))
  exact add_le_add (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (one_pos.trans_le hR) (radius_ge _ _ _)
      (neg_nonpos.mpr hδ.le)) (kernel_nonneg _ _ _)) le_rfl

end Squeezing.WaveLocalization

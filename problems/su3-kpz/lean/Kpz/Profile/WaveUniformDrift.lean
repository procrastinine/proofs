module

public import Kpz.Profile.WaveUniformLarge
public import Kpz.Profile.WaveUniformCut

/-!
# Cancellation of the first moment of the two clock weights

For the disk bound the drift is a rational function of the
translation parameter. The dilation below puts the two sites at
opposite displacements from a common centre. Its cubic identity
fixes the first moment exactly. The remaining error is estimated
by comparing the two denominators directly.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate

variable {R H u x b z d : ℝ}

def dilation (x u : ℝ) : ℝ := (1+x*u/2)^(-(1/3:ℝ))

def offset (x u : ℝ) := dilation x u * u / 2

def pair (x u b : ℝ) (f : ℝ → ℝ) :=
  dilation x u ^ 2 / u * f (b + offset x u) -
    (dilation x u ^ 2 / u + x * dilation x u ^ 2) * f (b - offset x u)

/-- Here `z` is the real part of a point of modulus `R`. -/
def kernel (R z t : ℝ) := 1 / (1 - 2*z*t + (R*t)^2)^2

lemma dilation_pos (hx : 0 ≤ x) (hu : 0 ≤ u) : 0 < dilation x u :=
  Real.rpow_pos_of_pos (by positivity) _

lemma dilation_le (hx : 0 ≤ x) (hu : 0 ≤ u) : dilation x u ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by norm_num)

lemma dilation_cube (hx : 0 ≤ x) (hu : 0 ≤ u) :
    dilation x u ^ 3 * (1+x*u/2) = 1 := by
  unfold dilation
  rw [← Real.rpow_mul_natCast (by positivity),
    show -(1/3:ℝ)*(↑(3:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one,inv_mul_cancel₀ (by positivity)]

lemma dilation_change (hx : 0 ≤ x) (hu : 0 ≤ u) :
    0 ≤ 1 - dilation x u ∧ 1 - dilation x u ≤ x*u/2 ∧
      0 ≤ 1 - dilation x u ^ 2 ∧ 1 - dilation x u ^ 2 ≤ x*u/2 := by
  have ha := dilation_pos hx hu
  have hb := dilation_le hx hu
  have hs : dilation x u ^ 2 ≤ dilation x u := by nlinarith only [ha,hb]
  have hc : dilation x u ^ 3 ≤ dilation x u ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hb
  have ht : dilation x u ^ 3 * (x*u/2) ≤ x*u/2 :=
    mul_le_of_le_one_left (by positivity) (hc.trans (hs.trans hb))
  refine ⟨sub_nonneg.mpr hb,?_,sub_nonneg.mpr (hs.trans hb),?_⟩ <;>
    linarith only [hs,hc,ht,dilation_cube hx hu]

lemma offset_bounds (hx : 0 ≤ x) (hu : 0 ≤ u) : 0 ≤ offset x u ∧ offset x u ≤ u/2 := by
  have ha := dilation_pos hx hu
  unfold offset
  exact ⟨by positivity,div_le_div_of_nonneg_right
    (mul_le_of_le_one_left hu (dilation_le hx hu)) (by norm_num)⟩

private lemma rational_cancel {P K a t : ℝ} (hu : 0 < u)
    (ha : a ^ 3 * (1+x*u/2) = 1) (ht : t = a*u/2)
    (hT : 0 < P^2 - K^2*t^2) :
    a^2/u * (1/(P+K*t)^2) - (a^2/u + x*a^2) * (1/(P-K*t)^2) =
      (-2*K*P - x*a^2*(P^2+K^2*t^2))/(P^2 - K^2*t^2)^2 := by
  have he : P^2 - K^2*t^2 = (P+K*t)*(P-K*t) := by ring
  rw [he] at hT ⊢
  obtain ⟨hp,hm⟩ := mul_ne_zero_iff.mp hT.ne'
  field_simp
  subst t
  linear_combination -2 * K * P * u * ha

private lemma pair_exact (hx : 0 ≤ x) (hu : 0 < u)
    {P K : ℝ} (hK : K = -2*z+2*R^2*b)
    (hP : P = 1-2*z*b+(R*b)^2 + R^2 * offset x u ^ 2)
    (hT : 0 < P^2 - K^2*offset x u ^ 2) :
    pair x u b (kernel R z) =
      (-2*K*P - x*dilation x u^2*(P^2+K^2*offset x u^2))/(P^2-K^2*offset x u^2)^2 := by
  unfold pair kernel
  rw [show 1-2*z*(b+offset x u)+(R*(b+offset x u))^2 =
        P+K*offset x u by rw [hK,hP]; ring,
      show 1-2*z*(b-offset x u)+(R*(b-offset x u))^2 =
        P-K*offset x u by rw [hK,hP]; ring]
  exact rational_cancel hu (dilation_cube hx hu.le) rfl hT

private lemma ratio_drift {N M T Q E : ℝ} (hR : 1 ≤ R) (hH : 0 ≤ H) (hE : 0 ≤ E)
    (ht : 4/5 ≤ T^2) (hq : 4/5 ≤ Q^4) (hd : |T^2-Q^4| ≤ 7*E)
    (hb : |M| ≤ 15*R) (hn : |N-M| ≤ 20*(R*E+H)) :
    |N / T^2 - M / Q^4| ≤ 200*(R*E+H) := by
  have hr : 0 < R := by linarith only [hR]
  have ht' : 0 < T^2 := by linarith only [ht]
  have hq' : 0 < Q^4 := by linarith only [hq]
  have hb' : |M / Q^4| ≤ 19*R := by
    rw [abs_div,abs_of_pos hq',div_le_iff₀ hq']
    linarith only [mul_le_mul_of_nonneg_left hq hr.le,hr,hb]
  have hh : |M / Q^4 * (T^2-Q^4)| ≤ 19*R * (7*E) := by
    rw [abs_mul]
    exact mul_le_mul hb' hd (abs_nonneg _) (by positivity)
  have ht₀ : T ≠ 0 := by rintro rfl; norm_num at ht'
  have hq₀ : Q ≠ 0 := by rintro rfl; norm_num at hq'
  rw [show N/T^2-M/Q^4 = (N-M-M/Q^4*(T^2-Q^4))/T^2 by field_simp; ring,
    abs_div,abs_of_pos ht',div_le_iff₀ ht']
  apply (abs_sub _ _).trans
  linarith only [hn,hh,hH,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ R*E+H),
    mul_nonneg hr.le hE]

private lemma rational_drift {P Q K Y A E : ℝ}
    (hR : 1 ≤ R) (hH : 0 ≤ H) (hx : x ∈ Icc (0:ℝ) 5)
    (hE : 0 ≤ E) (he : E ≤ 1/10000)
    (ha : A ∈ Icc (0:ℝ) 1) (hc : 1-A ≤ 5*H/2)
    (hq : Q ∈ Icc (97/100:ℝ) (103/100)) (hp : Q ≤ P) (hf : P-Q ≤ E/4)
    (hy : 0 ≤ Y) (hb : Y ≤ 9*E/4) (hk : |K| ≤ 3*R) :
    0 < P^2-Y ∧
      |(-2*K*P-x*A*(P^2+Y))/(P^2-Y)^2 - (-2*K*Q-x*Q^2)/Q^4| ≤ 200*(R*E+H) := by
  have hr : 0 < R := by linarith only [hR]
  obtain ⟨hq₁,hq₂⟩ := hq
  have hq₀ : 0 ≤ Q := by linarith only [hq₁]
  have hp₀ := hq₀.trans hp
  have hp' : P ≤ 104/100 := by linarith only [hf,he,hq₂]
  have hsq : 94/100 ≤ Q^2 := by nlinarith only [hq₁]
  have hsq' : Q^2 ≤ 107/100 := by nlinarith only [hq₀,hq₂]
  have hs : 0 ≤ P^2-Q^2 := sub_nonneg.mpr (pow_le_pow_left₀ hq₀ hp 2)
  have hs' : P^2-Q^2 ≤ 3*E/5 := by
    have hh := mul_le_mul hf (add_le_add hp' hq₂) (add_nonneg hp₀ hq₀)
      (by positivity : 0 ≤ E/4)
    linarith only [hh,hE]
  have hT : 9/10 ≤ P^2-Y := by linarith only [hsq,hs,hb,he]
  have hT' : P^2-Y ≤ 11/10 := by linarith only [hsq',hs',hy,he]
  have hg : |P^2-Y-Q^2| ≤ 3*E := by
    rw [abs_le]
    constructor <;> linarith only [hs,hs',hy,hb,hE]
  have hd : |(P^2-Y)^2-Q^4| ≤ 7*E := by
    rw [show (P^2-Y)^2-Q^4 = (P^2-Y-Q^2) * (P^2-Y+Q^2) by ring,abs_mul,
      abs_of_nonneg (by linarith only [hT,hsq] : 0 ≤ P^2-Y+Q^2)]
    have hh := mul_le_mul hg (add_le_add hT' hsq') (by linarith only [hT,hsq])
      (by positivity : 0 ≤ 3*E)
    linarith only [hh,hE]
  refine ⟨by linarith only [hT],ratio_drift hR hH hE
    (by nlinarith only [hT]) (by nlinarith only [hsq]) hd ?_ ?_⟩
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hq₀,abs_mul,abs_of_nonneg hx.1,
      abs_of_nonneg (sq_nonneg Q),abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hR,mul_le_mul hk hq₂ hq₀ (by positivity : 0 ≤ 3*R),
      mul_le_mul hx.2 hsq' (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 5)]
  · have hA : |A*(P^2+Y)-Q^2| ≤ 3*E + 3*H := by
      rw [abs_le]
      constructor
      · have hh := mul_le_mul hc hsq' (sq_nonneg _) (by positivity : 0 ≤ 5*H/2)
        linarith only [hh, mul_nonneg ha.1 (add_nonneg hs hy),hH,hE]
      · linarith only [mul_le_of_le_one_left (add_nonneg (sq_nonneg P) hy) ha.2,
          hs',hb,hE,hH]
    rw [show -2*K*P-x*A*(P^2+Y)-(-2*K*Q-x*Q^2) =
        (-2*K)*(P-Q)-x*(A*(P^2+Y)-Q^2) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_nonneg (sub_nonneg.mpr hp),abs_mul,abs_of_nonneg hx.1]
    have hh := mul_le_mul hk hf (sub_nonneg.mpr hp) (by positivity : 0 ≤ 3*R)
    linarith only [hh,mul_le_mul hx.2 hA (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 5),
      mul_le_mul_of_nonneg_right hR hE,hE,hH]

private def tangent (x H R z : ℝ) :=
  let Q := 1 - 2*z*(H/2) + (R*(H/2))^2
  let K := -2*z + 2*R^2*(H/2)
  (-2*K*Q - x*Q^2)/Q^4

private lemma drift_deviation (hR : 1 ≤ R) (hz : |z| ≤ R) (h : R * H ≤ 1/100)
    (hx : x ∈ Icc (0:ℝ) 5) (hu : 0 < u) (huH : u ≤ H) :
    |pair x u (H/2) (kernel R z) - tangent x H R z| ≤ 200*(R*(R*H)^2+H) := by
  have hr : 0 < R := by linarith only [hR]
  have hH := hu.trans_le huH
  let Q := 1 - 2*z*(H/2) + (R*(H/2))^2
  let K := -2*z + 2*R^2*(H/2)
  let P := Q + R^2 * offset x u ^ 2
  have he : (R*H)^2 ≤ 1/10000 := by
    exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (by norm_num)
  obtain ⟨hw,hw'⟩ := abs_le.mp hz
  have hq : Q ∈ Icc (97/100:ℝ) (103/100) := by
    unfold Q
    constructor <;>
      linarith only [h,he,sq_nonneg (R*H),mul_le_mul_of_nonneg_right hw hH.le,
        mul_le_mul_of_nonneg_right hw' hH.le]
  have hk : |K| ≤ 3*R := by
    unfold K
    rw [abs_le]
    constructor <;>
      linarith only [hw,hw',mul_le_mul_of_nonneg_left h hr.le,hr,
        mul_nonneg (sq_nonneg R) hH.le]
  obtain ⟨ht,ht'⟩ := offset_bounds hx.1 hu.le
  have ht₂ : offset x u ^ 2 ≤ (H/2)^2 :=
    pow_le_pow_left₀ ht (ht'.trans (by linarith only [huH])) _
  have hp : Q ≤ P := le_add_of_nonneg_right (by positivity)
  have hf : P-Q ≤ (R*H)^2/4 := by
    unfold P
    linarith only [mul_le_mul_of_nonneg_left ht₂ (sq_nonneg R)]
  have hb : K^2 * offset x u ^ 2 ≤ 9*(R*H)^2/4 := by
    have hk₂ : K^2 ≤ (3*R)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hk _
    linarith only [mul_le_mul hk₂ ht₂ (sq_nonneg _) (sq_nonneg _)]
  have ha := dilation_change hx.1 hu.le
  obtain ⟨hT,hD⟩ := rational_drift hR hH.le hx (sq_nonneg _) he
    (A := dilation x u ^ 2) ⟨sq_nonneg _,sub_nonneg.mp ha.2.2.1⟩
    (by linarith only [ha.2.2.2,mul_le_mul_of_nonneg_right hx.2 hu.le,huH])
    hq hp hf (by positivity) hb hk
  rw [pair_exact hx.1 hu (K := K) (P := P) rfl rfl hT]
  exact hD

theorem drift_difference {v : ℝ} (hR : 1 ≤ R) (hz : |z| ≤ R) (h : R * H ≤ 1/100)
    (hx : x ∈ Icc (0:ℝ) 5) (hv : 0 < v) (hvH : v ≤ H) :
    |pair x v (H/2) (kernel R z) - pair x H (H/2) (kernel R z)| ≤
      400*(R*(R*H)^2+H) := by
  apply (abs_sub_le _ (tangent x H R z) _).trans
  rw [abs_sub_comm (tangent x H R z)]
  linarith only [drift_deviation hR hz h hx hv hvH,
    drift_deviation hR hz h hx (hv.trans_le hvH) le_rfl]

end Kpz.Profile.UniformColour.Certificate

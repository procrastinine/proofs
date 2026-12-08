import Kpz.Transport.MomentumRow
import Kpz.Transport.ClippedCurrent

/-! Scalar sufficient conditions for the one-rapidity row inequality. -/
noncomputable section
open Real MeasureTheory
namespace Kpz.Transport.Scalar

def rowFactor (k W : ℝ) := ‖1 - ((1-1/W : ℝ) : ℂ) * Complex.exp (-(k:ℂ)*Complex.I)‖
def oneRow (μ : Measure ℝ) (d s : ℕ) (u k h : ℝ) : Prop :=
  2*|u| * gam d s / (Wu s u)^2 ≤
    sqrt ((1+(1-1/Wu s u))*gam d s/Wu s u) * sqrt (psi μ h) + rowFactor k (Wu s u) * rbar μ h

def rowAmplitude (d s : ℕ) (u h : ℝ) :=
  2*|u| * gam d s/Wu s u - gam d s*(2-1/Wu s u)*Wu s u*h/2

def tiltedCurrent (μ : Measure ℝ) (h : ℝ) := ∫ ω : ℝ, (h + sqrt (h^2+ω^2))⁻¹ ∂μ

def rowWidth (s : ℕ) : ℝ := ((s:ℝ)+1)/2

lemma width_one {s : ℕ} (hs : 1 ≤ s) : 1 ≤ rowWidth s := by
  have : (1:ℝ) ≤ s := by exact_mod_cast hs
  unfold rowWidth; linarith

lemma width_sq (s : ℕ) (u : ℝ) : Wu s u = |u|^2 + (rowWidth s)^2 := by
  rw [sq_abs]; unfold Wu rowWidth; ring

lemma gamma_width {d : ℕ} (hd : 2 ≤ d) (s : ℕ) : gam d s ≤ 2*(rowWidth s)^2 := by
  unfold gam rowWidth
  rw [div_le_iff₀ (by positivity)]
  have h : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (s:ℝ)), Nat.cast_nonneg (α:=ℝ) s]

lemma width_rate (s : ℕ) (u : ℝ) {a W : ℝ} (ha : a = rowWidth s) (hW : W = Wu s u)
    (ha0 : 0 < a) : 2*|u| * a ≤ W ∧ 27*u^2*a^4 ≤ 4*W^3 := by
  have e : W = |u|^2+a^2 := by rw [hW, ha, width_sq]
  refine ⟨by nlinarith [sq_nonneg (|u| - a)], ?_⟩
  rw [e, sq_abs]
  nlinarith only [mul_nonneg (sq_nonneg (2*u^2-a^2)) (by positivity : 0 ≤ u^2+4*a^2)]

lemma gamma_uniform {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    16*gam d s ≤ (3/5:ℝ)*27*(rowWidth s)^4 := by
  by_cases e : s = 1
  · subst s; simp [gam, rowWidth]; field_simp; nlinarith [Nat.cast_nonneg (α:=ℝ) d]
  · have ha : 3/2 ≤ rowWidth s := by
      have : (2:ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
      unfold rowWidth; linarith
    have a2 : 9/4 ≤ (rowWidth s)^2 := by nlinarith [sq_nonneg (rowWidth s - 3/2)]
    nlinarith [gamma_width hd s, mul_nonneg (sq_nonneg (rowWidth s)) (sub_nonneg.mpr a2)]

lemma factor_sq (k W : ℝ) :
    rowFactor k W ^ 2 = (1/W)^2 + (1-1/W)*Dk k^2 := by
  rw [rowFactor, norm_one_sub_sq]; ring

lemma factor_ge {W : ℝ} (hW : 1 ≤ W) (k : ℝ) : 1/W ≤ rowFactor k W := by
  have hp : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hl : 0 ≤ 1-1/W := sub_nonneg.mpr ((div_le_one hp).2 hW)
  have hn : 0 ≤ rowFactor k W := norm_nonneg _
  nlinarith [factor_sq k W, mul_nonneg hl (sq_nonneg (Dk k)), one_div_pos.mpr hp]

lemma row_of_scaled {μ : Measure ℝ} {d s : ℕ} {u k h : ℝ} (hs : 1 ≤ s)
    (hyp : 2*|u| * gam d s/Wu s u ≤ sqrt (gam d s * Wu s u) * sqrt (psi μ h) + rbar μ h) :
    oneRow μ d s u k h := by
  let W := Wu s u
  have hW1 := one_le_Wu hs u
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one hW1
  have hlambda : 0 ≤ 1-1/W := sub_nonneg.mpr ((div_le_one hW).2 hW1)
  have hg := gam_nonneg d s
  have hr : 0 ≤ rbar μ h := integral_nonneg fun ω => inv_nonneg.mpr (abs_nonneg ω)
  have hψ := sqrt_nonneg (psi μ h)
  have b : sqrt (gam d s * W) ≤ sqrt ((1+(1-1/W))*gam d s/W) * W := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) hg) hW.le)]
    field_simp
    nlinarith [mul_nonneg hlambda (mul_nonneg hg hW.le)]
  have c : rbar μ h ≤ (rowFactor k W * W) * rbar μ h := by
    apply le_mul_of_one_le_left hr
    exact (div_le_iff₀ hW).mp (factor_ge hW1 k)
  change 2*|u| * gam d s/W ≤ _ at hyp
  change 2*|u| * gam d s/W^2 ≤ _
  rw [pow_two, ← div_div, div_le_iff₀ hW]
  nlinarith [mul_le_mul_of_nonneg_right b hψ]

/-- A sufficient condition in terms of closed-window mass or the inverse tail. -/
theorem row_of_mass_or_product {μ : Measure ℝ} {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (u k h : ℝ) (hyp : 3/5 ≤ psi μ h ∨ 11/5 ≤ rbar μ h * sqrt (psi μ h)) :
    oneRow μ d s u k h := by
  apply row_of_scaled hs
  let a := rowWidth s
  let W := Wu s u
  let g := gam d s
  let P := psi μ h
  let R := rbar μ h
  change 2*|u| * g/W ≤ sqrt (g*W)*sqrt P + R
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (width_one hs)
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one (one_le_Wu hs u)
  have hg : 0 ≤ g := gam_nonneg _ _
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have hR : 0 ≤ R := integral_nonneg fun ω => inv_nonneg.mpr (abs_nonneg ω)
  have hrate := width_rate s u (a:=a) (W:=W) rfl rfl ha
  by_cases e : 2*|u| * g/W ≤ sqrt (g*W)*sqrt P
  · linarith
  have hbig := (lt_div_iff₀ hW).mp (lt_of_not_ge e)
  have hsquare := mul_self_lt_mul_self (by positivity : 0 ≤ sqrt (g*W)*sqrt P*W) hbig
  have e2 : (sqrt (g*W)*sqrt P*W)^2 = g*W*P*W^2 := by
    rw [mul_pow, mul_pow, sq_sqrt (mul_nonneg hg hW.le), sq_sqrt hP]
  have e3 : (2*|u| * g)^2 = 4*u^2*g^2 := by rw [mul_pow, mul_pow, sq_abs]; ring
  have hsmall : P*W^3 < 4*u^2*g := by
    refine lt_of_mul_lt_mul_right ?_ hg
    nlinarith only [hsquare, e2,e3]
  have hc : P*(27*a^4) < 16*g := by
    refine lt_of_mul_lt_mul_right ?_ (pow_nonneg hW.le 3)
    nlinarith only [mul_lt_mul_of_pos_right hsmall (by positivity : 0 < 27*a^4),
      mul_le_mul_of_nonneg_right hrate.2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hg)]
  rcases hyp with h | h
  · change 3/5 ≤ P at h
    have hu := gamma_uniform hd hs
    change 16*g ≤ 3/5*27*a^4 at hu
    nlinarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 27*a^4)]
  · change 11/5 ≤ R*sqrt P at h
    have gw : g ≤ 2*a^2 := gamma_width hd s
    have hroot : 2*a*sqrt P < 11/5 := by
      have hP' : P*27*a^2 < 32 := by
        refine lt_of_mul_lt_mul_right ?_ (sq_nonneg a)
        nlinarith only [hc,gw]
      have hp := Real.sq_sqrt hP
      nlinarith [mul_nonneg (by positivity : 0 ≤ 2*a*sqrt P) (by norm_num : (0:ℝ) ≤ 11/5),
        congrArg (fun z : ℝ => 4*a^2*z) hp, sq_nonneg (2*a*sqrt P-11/5)]
    have hRlarge : 2*a ≤ R := by
      by_contra! hn
      nlinarith [mul_le_mul_of_nonneg_right hn.le (sqrt_nonneg P)]
    have hL : 2*|u| * g/W ≤ 2*a := by
      apply (div_le_iff₀ hW).mpr
      nlinarith [mul_le_mul_of_nonneg_left gw (abs_nonneg u), mul_le_mul_of_nonneg_right hrate.1 ha.le]
    linarith [mul_nonneg (sqrt_nonneg (g*W)) (sqrt_nonneg P)]

end Kpz.Transport.Scalar

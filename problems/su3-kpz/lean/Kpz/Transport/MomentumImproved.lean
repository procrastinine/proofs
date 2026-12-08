import Kpz.Transport.MomentumTwoParam
import Kpz.Transport.MomentumWindows
import Kpz.Transport.TimeAverage

/-! Improved zero-momentum constant from the smoothed clipped current. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped Topology
namespace Kpz.Transport

open Kpz.Rows Kpz.Setting
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The smoothed inverse-frequency weight. -/
def smoothInv (h ω : ℝ) := (h+sqrt (h^2+ω^2))⁻¹

def smoothCurrent (μ : Measure ℝ) (h : ℝ) := ∫ ω, smoothInv h ω ∂μ

def improvedConstant (d : ℕ) := (2/3:ℝ)^((1:ℝ)/3) / (2*((d:ℝ)+1)^((4:ℝ)/3))

lemma improvedConstant_pos (d : ℕ) : 0 < improvedConstant d := by dsimp [improvedConstant]; positivity

private lemma xi_inv_scale {h : ℝ} (hh : 0 < h) (ω : ℝ) : h*xi h⁻¹ ω = smoothInv h ω := by
  have hs : sqrt (1+(h⁻¹)^2*ω^2) = sqrt (h^2+ω^2)/h := by
    rw [show 1+(h⁻¹)^2*ω^2=(h^2+ω^2)/h^2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq hh.le]
  unfold xi smoothInv; rw [hs]; field_simp

theorem smooth_le_clipped (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ} (hh : 0 < h) :
    smoothCurrent μ h ≤ clippedCurrent μ h := by
  have H (ω : ℝ) : smoothInv h ω ≤ clippedInv h ω := by
    apply inv_anti₀ (hh.trans_le (le_max_left _ _))
    apply max_le (by linarith [sqrt_nonneg (h^2+ω^2)]) 
    have hs : |ω| ≤ sqrt (h^2+ω^2) := (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
      (by rw [sq_abs]; linarith [sq_nonneg h])
    linarith
  exact integral_mono_of_nonneg (ae_of_all _ fun ω => show 0 ≤ smoothInv h ω from inv_nonneg.mpr (add_nonneg hh.le (sqrt_nonneg _)))
    (integrable_clippedInv μ hh) (ae_of_all _ H)

/-- The all-rapidity inequality at zero momentum, with the smoothed clipping kernel. -/
theorem momentum_smooth_row (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {s : ℕ} (hs : 1 ≤ s) (u : ℝ) {h : ℝ} (hh : 0 < h) :
    2*|u| *gam d s/Wu s u - gam d s*(1+(1-1/Wu s u))*Wu s u/2*h ≤ smoothCurrent (Ik q 0) h := by
  have H := momentum_two_parameter hd hH h0 htr hs u h⁻¹ 0
  let W := Wu s u
  have hW : 0 < W := zero_lt_one.trans_le (one_le_Wu hs u)
  have he : ‖(1:ℂ)-((1-1/W:ℝ):ℂ)‖ = 1/W := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      show 1-(1-1/W) = 1/W by ring,abs_of_pos (by positivity)]
  have hr : smoothCurrent (Ik q 0) h = h*∫ ω,xi h⁻¹ ω ∂Ik q 0 := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun ω => (xi_inv_scale hh ω).symm)
  simp only [Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,mul_one,Real.cos_zero] at H
  change _ ≤ ‖(1:ℂ)-((1-1/W:ℝ):ℂ)‖^2 * _ at H
  rw [he,abs_of_pos (inv_pos.mpr hh),show 1-(1-1/Wu s u)=1/W by dsimp [W]; ring,
    abs_of_pos (one_div_pos.mpr hW)] at H
  rw [hr]
  change 2*|u| *gam d s/W - gam d s*(1+(1-1/W))*W/2*h ≤ _
  change h⁻¹*(2*|u| *gam d s/W^2)*(1/W)-gam d s*(1+(1-1/W))/(2*W) ≤ (1/W)^2*_ at H
  field_simp at H ⊢; linarith

/-- The explicit larger constant for the smoothed and original currents at zero momentum. -/
theorem momentum_improved_constant (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {h : ℝ} (hh : 0 < h) (hcap : h ≤ 2/(3*((d:ℝ)+1))) :
    improvedConstant d/h^((1:ℝ)/3) ≤ smoothCurrent (Ik q 0) h ∧
      smoothCurrent (Ik q 0) h ≤ clippedCurrent (Ik q 0) h := by
  refine ⟨?_,smooth_le_clipped _ hh⟩
  let n := (d:ℝ)+1
  have hn : 0 < n := by dsimp [n]; positivity
  let x := (2/(3*n*h))^((1:ℝ)/3)
  have hz : 1 ≤ 2/(3*n*h) := (le_div_iff₀ (by positivity)).mpr
    (by change h ≤ 2/(3*n) at hcap; rw [le_div_iff₀ (by positivity)] at hcap; linarith)
  have hx : 1 ≤ x := Real.one_le_rpow hz (by norm_num)
  have hx3 : x^3 = 2/(3*n*h) := by dsimp [x]; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  let s := ⌊x⌋₊
  have hs : 1 ≤ s := Nat.le_floor (by simpa using hx)
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hsx : (s:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxs : x/2 ≤ s := by linarith [Nat.lt_floor_add_one x]
  let u := ((s:ℝ)+1)/2
  let W := Wu s u
  have hW : W = ((s:ℝ)+1)^2/2 := by dsimp [W,Wu,u]; ring
  have hw : 0 < W := by rw [hW]; positivity
  have hg : gam d s ≤ (s:ℝ)^2 := by
    unfold gam; rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (Nat.cast_nonneg (α:=ℝ) d)) (sub_nonneg.mpr hs')]
  have hg' : (s:ℝ)*((s:ℝ)+1)/n ≤ gam d s := by
    unfold gam n; apply div_le_div_of_nonneg_right _ (by positivity)
    have dd : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    nlinarith [mul_le_mul_of_nonneg_left dd (Nat.cast_nonneg s)]
  have hl : 2*(s:ℝ)/n ≤ 2*|u| *gam d s/W := by
    rw [abs_of_pos (show 0 < u by dsimp [u]; positivity),hW]
    rw [div_le_iff₀ hn] at hg'
    dsimp [u]; field_simp; nlinarith [mul_le_mul_of_nonneg_right hg' (by positivity : 0 ≤ (s:ℝ)+1)]
  have hcost : gam d s*(1+(1-1/W))*W/2 ≤ 3/2*(s:ℝ)^4 := by
    have he : (1+(1-1/W))*W = (s:ℝ)*((s:ℝ)+2) := by
      rw [hW]; field_simp; ring
    rw [mul_assoc (gam d s),he]
    have H := mul_le_mul hg (show (s:ℝ)*((s:ℝ)+2) ≤ 3*(s:ℝ)^2 by nlinarith)
      (by positivity) (sq_nonneg _)
    nlinarith
  have hss := pow_le_pow_left₀ (Nat.cast_nonneg s) hsx 3
  rw [hx3,le_div_iff₀ (by positivity)] at hss
  have hsbound : (3/2)*(s:ℝ)^4*h ≤ (s:ℝ)/n := by
    rw [le_div_iff₀ hn]; nlinarith only [mul_le_mul_of_nonneg_right hss (Nat.cast_nonneg s)]
  have hrow := momentum_smooth_row hd hH h0 htr hs u hh
  change 2*|u| *gam d s/W - gam d s*(1+(1-1/W))*W/2*h ≤ _ at hrow
  have hsmooth : (s:ℝ)/n ≤ smoothCurrent (Ik q 0) h := by
    rw [mul_div_assoc] at hl
    linarith [mul_le_mul_of_nonneg_right hcost hh.le]
  have hid : improvedConstant d/h^((1:ℝ)/3) = x/(2*n) := by
    have hn4 : n^((4:ℝ)/3) = n*n^((1:ℝ)/3) := by
      rw [show (4:ℝ)/3=1+1/3 by norm_num, Real.rpow_add hn,Real.rpow_one]
    change (2/3:ℝ)^((1:ℝ)/3)/(2*n^((4:ℝ)/3))/h^((1:ℝ)/3)=_
    dsimp [x]; rw [show 2/(3*n*h) = (2/3)/(n*h) by ring,
      Real.div_rpow (x:=2/3) (y:=n*h) (by norm_num) (by positivity), Real.mul_rpow hn.le hh.le,hn4]; ring
  rw [hid]; apply le_trans _ hsmooth
  rw [div_le_div_iff₀ (by positivity) hn]; nlinarith only [mul_le_mul_of_nonneg_right hxs hn.le]

/-- The improved constant is small enough for the window threshold. -/
lemma improvedConstant_le (d : ℕ) : improvedConstant d ≤ 1/(2*((d:ℝ)+1)) := by
  let n := (d:ℝ)+1
  have hn : 1 ≤ n := by dsimp [n]; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have hnp := zero_lt_one.trans_le hn
  have h₁ : (2/3:ℝ)^((1:ℝ)/3) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have h₂ : n ≤ n^((4:ℝ)/3) := by
    nth_rw 1 [← Real.rpow_one n]
    apply Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  exact div_le_div₀ (by norm_num) h₁ (by positivity) (by nlinarith : 2*n ≤ 2*n^((4:ℝ)/3))

theorem momentum_improved_frequently (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {a : ℝ} (ha : a < improvedConstant d/3) (v₀ : ℝ) (hv₀ : 0 < v₀) :
    ∃ v, 0 < v ∧ v < v₀ ∧ a*v^((2:ℝ)/3) ≤ psi (Ik q 0) v := by
  apply spectral_frequently_of_clipped (Ik_univ hH h0 htr _)
    (by positivity : 0 < 2/(3*((d:ℝ)+1))) _ ha v₀ hv₀
  intro h hh hsmall
  have H := momentum_improved_constant hd hH h0 htr hh hsmall
  exact H.1.trans H.2

theorem momentum_improved_spectral_windows (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
    ∀ h : ℝ, 0 < h → h < (improvedConstant d/(6*exp 1))^3 →
      ∃ v ∈ Icc h (h*((18*C/improvedConstant d)*exp (C*Phi (log (1/h))))^3),
        improvedConstant d/6*v^((2:ℝ)/3) ≤ psi (Ik q 0) v := by
  let n := (d:ℝ)+1
  have hn : 1 ≤ n := by dsimp [n]; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have hn0 := zero_lt_one.trans_le hn
  let c := improvedConstant d
  have hc := improvedConstant_pos d
  have hcn : c ≤ 1/(2*n) := improvedConstant_le d
  have hc1 : c ≤ 1 := hcn.trans ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨A,hA,endp⟩ := Kpz.Main.endpoint hd
  let C := max 1 A
  have hC : 1 ≤ C := le_max_left _ _
  have hAC : A ≤ C := le_max_right _ _
  refine ⟨C,hC,?_⟩
  intro q hH h0 htr h hh hcut
  have hv : c/(6*exp 1) ≤ c := (div_le_self hc.le (by linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)]))
  have hcube : (c/(6*exp 1))^3 ≤ c := by
    have hxx : 0 ≤ c/(6*exp 1) := div_nonneg hc.le (by positivity)
    have hxp : (c/(6*exp 1))^2 ≤ 1 := by simpa using pow_le_pow_left₀ hxx (hv.trans hc1) 2
    nlinarith [mul_le_mul_of_nonneg_right hxp hxx]
  have hsmall : h ≤ 2/(3*n) := by
    have h := hcut.le.trans (hcube.trans hcn)
    exact h.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith))
  have hlow := momentum_improved_constant hd hH h0 htr hh hsmall
  apply spectral_window_of_clipped (Ik_univ hH h0 htr 0) hc (hc1.trans hC)
    hh hcut (hlow.1.trans hlow.2)
  intro v hv hve
  have H := endp q hH h0 htr 0 v hv hve
  apply H.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right hAC (Real.rpow_nonneg hv.le _))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hAC (Phi_nonneg _))) (exp_pos _).le (by positivity)

/-- Improved weighted second-moment estimate for every time above the explicit threshold. -/
theorem momentum_improved_time_average (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {T : ℝ} (ht : (3/2)*((d:ℝ)+1) ≤ T) :
    11/12*improvedConstant d*T^((1:ℝ)/3) ≤ ∫ t in Ioc 0 T,
      (∑' x : ℤ, (x:ℝ)^2*ct q t x)/t^2 := by
  have ht0 : 0 < T := lt_of_lt_of_le (by positivity) ht
  have hi : T⁻¹ ≤ 2/(3*((d:ℝ)+1)) := by
    rw [← one_div, div_le_div_iff₀ ht0 (by positivity)]; linarith
  have hs := momentum_improved_constant hd hH h0 htr (inv_pos.mpr ht0) hi
  have h := hs.1.trans hs.2
  rw [Real.inv_rpow ht0.le,div_inv_eq_mul] at h
  obtain ⟨c,_,hX⟩ := Kpz.ZeroMomentum.exists_concrete_chainZero hd
  obtain ⟨X,hI,_,hct⟩ := hX q hH h0 htr
  have H := time_average_clipped X ht0
  simp only [X2,hct,hI] at H
  linarith

end Kpz.Transport

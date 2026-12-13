module

public import Kpz.Profile.WavePainlevePrimitive

/-!
# Centering the Airy integral

Write `p = √y` and `v = p⁴/9 + p t`. The shifted exponent has an
exact Gaussian factor in `t`. The standard leading asymptotics of the
Airy function and its derivative then determine the two coordinates
at every fixed `t`.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Kpz.Profile.Painleve

namespace Airy

def decay (v : ℝ) := 2*v*Real.sqrt v/3

def quarter (v : ℝ) := Real.sqrt (Real.sqrt v)

def airyFactor := 1 / (2*Real.sqrt Real.pi)

/-- The only asymptotic inputs on the Airy function and its derivative. -/
structure Asymptotics (A B : ℝ → ℝ) : Prop extends Equation A B where
  value : Tendsto (fun v => Real.exp (decay v) * A v * quarter v) atTop (𝓝 airyFactor)
  slope : Tendsto (fun v => Real.exp (decay v) * B v / quarter v) atTop (𝓝 (-airyFactor))

def scaledA (A : ℝ → ℝ) (v : ℝ) := Real.exp (decay v) * A v * (1+quarter v)
def scaledB (B : ℝ → ℝ) (v : ℝ) := Real.exp (decay v) * B v / (1+quarter v)

variable {A B : ℝ → ℝ} {P : ℝ → Form ℝ} {p v r : ℝ}

lemma quarter_tendsto : Tendsto quarter atTop atTop :=
  Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop

lemma Asymptotics.scaledA_limit (h : Asymptotics A B) :
    Tendsto (scaledA A) atTop (𝓝 airyFactor) := by
  have ht := h.value.mul ((tendsto_inv_atTop_zero.comp quarter_tendsto).add_const 1)
  rw [zero_add,mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
  have hq : 0 < quarter v := by unfold quarter; positivity
  simp only [Function.comp_apply,scaledA]
  field_simp

lemma Asymptotics.scaledB_limit (h : Asymptotics A B) :
    Tendsto (scaledB B) atTop (𝓝 (-airyFactor)) := by
  have ht := h.slope.div ((tendsto_inv_atTop_zero.comp quarter_tendsto).add_const 1)
    (by norm_num : (0:ℝ)+1 ≠ 0)
  rw [zero_add,div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
  have hq : 0 < quarter v := by unfold quarter; positivity
  simp only [Pi.div_apply,Function.comp_apply,scaledB]
  field_simp

private lemma global_bound {f : ℝ → ℝ} {c : ℝ} (hc : Continuous f)
    (ht : Tendsto f atTop (𝓝 c)) : ∃ C : ℝ, 0 < C ∧ ∀ v, 0 ≤ v → |f v| ≤ C := by
  obtain ⟨v₀,h₀⟩ := eventually_atTop.mp (ht.abs.eventually_lt_const
    (show |c| < |c|+1 by linarith))
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := v₀)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max (|c|+1) D,lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro v hv
  rcases le_total v₀ v with h|h
  · exact (h₀ v h).le.trans (le_max_left _ _)
  exact (show |f v| ≤ D by simpa using hD v ⟨hv,h⟩).trans (le_max_right _ _)

theorem Asymptotics.bounds (h : Asymptotics A B) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, 0 ≤ v → |scaledA A v| ≤ C ∧ |scaledB B v| ≤ C := by
  have hA := h.cont_first
  have hB := h.cont_second
  have hc : Continuous (scaledA A) := by unfold scaledA decay quarter; fun_prop
  have hd : Continuous (scaledB B) := by
    unfold scaledB decay quarter
    fun_prop (disch := intro v; positivity)
  obtain ⟨C,hc',he⟩ := global_bound hc h.scaledA_limit
  obtain ⟨D,_,hf⟩ := global_bound hd h.scaledB_limit
  exact ⟨max C D, hc'.trans_le (le_max_left _ _), fun v hv =>
    ⟨(he v hv).trans (le_max_left _ _),(hf v hv).trans (le_max_right _ _)⟩⟩

def center (p t : ℝ) := p*t + p^4/9
def position (p t : ℝ) := unitVariable (p^2) (center p t)
def window (p : ℝ) := Ioc ((0-p^4/9)/p) ((p^4/2-p^4/9)/p)
def scale (p v : ℝ) := (1+quarter v)/p

lemma position_eq (hp : 0 < p) (t : ℝ) : position p t = 1/9 + t/p^3 := by
  unfold position unitVariable center
  field_simp
  ring

lemma position_limit (t : ℝ) : Tendsto (fun p => position p t) atTop (𝓝 (1/9)) := by
  have ht := ((tendsto_pow_atTop (n := 3) (by decide)).const_div_atTop t).const_add (1/9)
  rw [add_zero] at ht
  exact ht.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ hp => (position_eq hp t).symm)

lemma center_limit (t : ℝ) : Tendsto (fun p => center p t) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_pow_atTop (n := 4) (by decide)).atTop_div_const
    (by norm_num : (0:ℝ) < 18))
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (position_limit t).eventually_const_lt (by norm_num : (1:ℝ)/18 < 1/9)] with p hp h
  unfold position unitVariable at h
  rw [lt_div_iff₀ (by positivity : 0 < (p^2)^2)] at h
  exact le_trans (by ring_nf; exact le_rfl) h.le

lemma in_window {t : ℝ} (hp : 0 < p) :
    t ∈ window p ↔ position p t ∈ Ioc 0 (1/2) := by
  unfold window position unitVariable center
  rw [mem_Ioc,mem_Ioc,div_lt_iff₀ hp,le_div_iff₀ hp,
    lt_div_iff₀ (by positivity : 0 < (p^2)^2),div_le_iff₀ (by positivity : 0 < (p^2)^2)]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

lemma window_eventually (t : ℝ) : ∀ᶠ p in atTop, t ∈ window p := by
  have h := position_limit t
  filter_upwards [eventually_gt_atTop (0:ℝ),
    h.eventually_const_lt (by norm_num : (0:ℝ)<1/9),
    h.eventually_lt_const (by norm_num : (1:ℝ)/9<1/2)] with p hp ha hb
  exact (in_window hp).mpr ⟨ha,hb.le⟩

lemma center_pos {t : ℝ} (hp : 0 < p) (ht : t ∈ window p) : 0 < center p t := by
  have he := ((in_window hp).mp ht).1
  unfold position unitVariable at he
  rwa [lt_div_iff₀ (by positivity : 0 < (p^2)^2),zero_mul] at he

lemma scale_eq {t : ℝ} (hp : 0 < p) (hv : 0 ≤ center p t) :
    scale p (center p t) = p⁻¹ + quarter (position p t) := by
  unfold scale quarter position unitVariable
  rw [Real.sqrt_div hv,Real.sqrt_sq (sq_nonneg _),Real.sqrt_div (Real.sqrt_nonneg _),
    Real.sqrt_sq hp.le,add_div,one_div]

lemma sqrt_ninth : Real.sqrt (1/9) = 1/3 := by
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  norm_num

lemma quarter_ninth : quarter (1/9) = (Real.sqrt 3)⁻¹ := by
  rw [quarter,sqrt_ninth,one_div,Real.sqrt_inv]

lemma scale_limit (t : ℝ) :
    Tendsto (fun p => scale p (center p t)) atTop (𝓝 ((Real.sqrt 3)⁻¹)) := by
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).add (position_limit t).sqrt.sqrt
  rw [zero_add,← show quarter (1/9) = Real.sqrt (Real.sqrt (1/9)) from rfl, quarter_ninth] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),window_eventually t] with p hp ht
  exact (scale_eq hp (center_pos hp ht).le).symm

def curvature (r : ℝ) :=
  2 * (Real.sqrt r + 1/6) / (Real.sqrt r + 1/3)^2

lemma curvature_min (hr : r ∈ Icc (0:ℝ) (1/2)) : 1/8 ≤ curvature r := by
  have hs : Real.sqrt r ≤ 1 := by
    rw [Real.sqrt_le_left zero_le_one]
    linarith [hr.2]
  unfold curvature
  rw [le_div_iff₀ (by positivity : 0 < (Real.sqrt r+1/3)^2)]
  nlinarith [Real.sqrt_nonneg r]

lemma exponent {t : ℝ} (hp : 0 < p) (hv : 0 ≤ center p t) :
    8/27 * (p^2)^3 + (p^2 * center p t - (p^2)^3/3) - 3 * decay (center p t) =
      -curvature (position p t)*t^2 := by
  let u := Real.sqrt (position p t)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hr : u^2 = center p t / (p^2)^2 :=
    Real.sq_sqrt (div_nonneg hv (sq_nonneg _))
  have he : center p t = p^4*u^2 := by
    rw [hr]
    field_simp
  have hs : Real.sqrt (center p t) = p^2*u := by
    rw [Real.sqrt_eq_iff_eq_sq hv (by positivity : 0 ≤ p^2*u)]
    rw [he]
    ring
  have ht : t = p^3*(u^2-1/9) := by
    rw [hr]
    unfold center
    field_simp
    ring
  have hw : curvature (position p t) * t^2 = 2 * (u+1/6)*p^6*(u-1/3)^2 := by
    change (2*(u+1/6)/(u+1/3)^2)*t^2 = _
    rw [ht]
    field_simp
    ring
  rw [decay,hs,he,neg_mul,hw]
  ring

lemma scale_bounds {t : ℝ} (hp : 1 ≤ p) (ht : t ∈ window p) :
    0 < scale p (center p t) ∧ scale p (center p t) ≤ 2 ∧
      (scale p (center p t))⁻¹ ≤ 18*(1+|t|) := by
  have hp' := zero_lt_one.trans_le hp
  have hv := center_pos hp' ht
  have he := (in_window hp').mp ht
  have hq : 0 ≤ quarter (position p t) := Real.sqrt_nonneg _
  have hr : quarter (position p t) ≤ 1 := by
    rw [quarter, Real.sqrt_le_left zero_le_one,one_pow,Real.sqrt_le_left zero_le_one,one_pow]
    linarith [he.2]
  rw [scale_eq hp' hv.le]
  refine ⟨by positivity,by linarith [inv_le_one_of_one_le₀ hp],?_⟩
  rcases le_total (1/18) (position p t) with hs|hs
  · have hq' : 1/3 ≤ quarter (position p t) := by
      rw [quarter,Real.le_sqrt (by norm_num : (0:ℝ)≤1/3) (Real.sqrt_nonneg _),
        Real.le_sqrt (by positivity : 0 ≤ ((1:ℝ)/3)^2) he.1.le]
      linarith
    exact (inv_le_inv₀ (by positivity) (by norm_num : (0:ℝ)<1/3) |>.mpr
      (show 1/3 ≤ p⁻¹ + quarter (position p t) by linarith [inv_pos.mpr hp'])).trans
      (by linarith [abs_nonneg t])
  have hs' : p^3 ≤ 18*|t| := by
    rw [position_eq hp'] at hs
    have hx : t / p^3 ≤ -(1:ℝ)/18 := by linarith
    rw [div_le_iff₀ (by positivity : (0:ℝ)<p^3)] at hx
    linarith [neg_le_abs t]
  have hx := inv_le_inv₀ (by positivity : 0 < p⁻¹ + quarter (position p t)) (inv_pos.mpr hp')
  refine (hx.mpr (le_add_of_nonneg_right hq)).trans ?_
  rw [inv_inv]
  have hz : p ≤ p^3 := by simpa using pow_le_pow_right₀ hp (show 1 ≤ 3 by decide)
  linarith

def focused (A B : ℝ → ℝ) (P : ℝ → Form ℝ) (p t : ℝ) :=
  Real.exp (-curvature (position p t) * t^2) *
    (P (position p t)).eval (scaledA A (center p t) / scale p (center p t))
      (scaledB B (center p t) * scale p (center p t))

def localized (A B : ℝ → ℝ) (P : ℝ → Form ℝ) (p : ℝ) :=
  (window p).indicator (focused A B P p)

def saddle : ℝ := airyFactor * Real.sqrt 3

lemma focused_eq {t : ℝ} (hp : 0 < p) (hv : 0 ≤ center p t) :
    focused A B P p t =
      p^3 * Real.exp (8/27*(p^2)^3) * amplitude A B P (p^2) (center p t) := by
  let v := center p t
  have hq : 0 < 1+quarter v := by unfold quarter; positivity
  have ha : scaledA A v / scale p v = (p*Real.exp (decay v)) * A v := by
    unfold scaledA scale
    field_simp
  have hb : scaledB B v * scale p v = (p*Real.exp (decay v)) * (B v/p^2) := by
    unfold scaledB scale
    field_simp
  have ht : Real.exp (-curvature (position p t) * t^2) * (p*Real.exp (decay v))^3 =
      p^3 * Real.exp (8/27*(p^2)^3) * tilt (p^2) v := by
    rw [← exponent hp hv,mul_pow, ← Real.exp_nat_mul, tilt]
    change Real.exp (8/27*(p^2)^3+(p^2*v-(p^2)^3/3)-3*decay v) *
      (p^3*Real.exp ((3:ℕ)*decay v)) = _
    push_cast
    rw [Real.exp_sub, Real.exp_add]
    field_simp
  rw [focused,ha,hb,Form.homogeneous,← mul_assoc,ht]
  unfold amplitude position
  simp only [v,mul_assoc]

theorem Asymptotics.localized_limit (h : Asymptotics A B) (hP : Regular P) (t : ℝ) :
    Tendsto (fun p => localized A B P p t) atTop
      (𝓝 (Real.exp (-(9/4)*t^2) * (P (1/9)).eval saddle (-(saddle/3)))) := by
  have h₁ := (h.scaledA_limit.comp (center_limit t)).div (scale_limit t) (by positivity)
  have h₂ := (h.scaledB_limit.comp (center_limit t)).mul (scale_limit t)
  rw [div_inv_eq_mul] at h₁
  have hx : -airyFactor * (Real.sqrt 3)⁻¹ = -(saddle/3) := by
    unfold saddle
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  rw [hx] at h₂
  have hr : ContinuousAt curvature (1/9) := by
    unfold curvature
    fun_prop (disch := positivity)
  have he : curvature (1/9) = 9/4 := by rw [curvature,sqrt_ninth]; norm_num
  have hc := Real.continuous_exp.continuousAt.tendsto.comp
    ((hr.tendsto.comp (position_limit t)).neg.mul_const (t^2))
  rw [he] at hc
  refine (hc.mul (hP.eval_limit (by norm_num : (1:ℝ)/9 ≠ 1) (position_limit t) h₁ h₂)).congr' ?_
  filter_upwards [window_eventually t] with p ht
  rw [localized,indicator_of_mem ht]
  rfl

end Airy

end Kpz.Profile.Painleve

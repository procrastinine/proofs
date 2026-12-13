module

public import Kpz.Profile.WaveUniformHeight

/-!
# Combining measurements at three rapidity steps

For three unit phases only the differences from one have to be
square-integrable. The coefficients 3, −3, 1 cancel the first two
powers of the squared step. An exact identity on the unit circle
controls the error in taking the same combination of the heights.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {A B C : Ω → ℂ} {D : Cut Ω} {u b x : ℝ}

structure UnitPhase (ν : Measure Ω) (A : Ω → ℂ) : Prop where
  measurable : Measurable A
  unit : ∀ y, ‖A y‖ = 1
  finite : MemLp (1-A) 2 ν

namespace UnitPhase

lemma mul (ha : UnitPhase ν A) (hb : UnitPhase ν B) : UnitPhase ν (A*B) := by
  have hm : Measurable (A*B) := ha.measurable.mul hb.measurable
  refine ⟨hm,fun y => by simp [ha.unit,hb.unit],?_⟩
  refine (ha.finite.norm.add hb.finite.norm).mono'
    (measurable_const.sub hm).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.one_apply,Pi.add_apply]
  rw [show 1-A y*B y = (1-A y)+A y*(1-B y) by ring]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul,ha.unit,one_mul]

lemma div (ha : UnitPhase ν A) (hb : UnitPhase ν B) : UnitPhase ν (A/B) := by
  have hm : Measurable (A/B) := ha.measurable.div hb.measurable
  refine ⟨hm,fun y => by simp [ha.unit,hb.unit],?_⟩
  refine (ha.finite.norm.add hb.finite.norm).mono'
    (measurable_const.sub hm).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have h : B y ≠ 0 := norm_ne_zero_iff.mp ((hb.unit y).trans_ne one_ne_zero)
  simp only [Pi.sub_apply,Pi.div_apply,Pi.one_apply,Pi.add_apply]
  rw [show 1-A y/B y = ((1-A y)-(1-B y))/B y by field_simp; ring,
    norm_div,hb.unit,div_one]
  exact norm_sub_le _ _

lemma pow (ha : UnitPhase ν A) (k : ℕ) : UnitPhase ν (A^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨measurable_const,fun _ => norm_one,by rw [sub_self]; exact MemLp.zero⟩
  | succ k ih => rw [pow_succ]; exact ih.mul ha

private lemma defect (a b c : ℂ) (hb : b ≠ 0) :
    a/b * (3*a - 3*b + c - (a/b)^3*c) =
      b * ((1-a/b)^3 + (a*c/b^2-1)*(1-(a/b)^3)) := by
  field_simp
  ring

private lemma triple (p : ℂ) (h : ‖p‖ = 1) : ‖1-p^3‖ ≤ 3*‖1-p‖ := by
  rw [show 1-p^3 = (1+p+p^2)*(1-p) by ring,norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow,h]
  linarith only [norm_add_le (1:ℂ) p,h,norm_one (α := ℂ)]

private lemma modulus {a : ℂ} (ha : ‖a‖ = 1) : ‖1-a‖^2 = 2 - 2*a.re := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_one,ha,one_mul,Complex.conj_re]
  ring

lemma combine_point {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    |3*‖1-a‖^2 - 3*‖1-b‖^2 + ‖1-c‖^2 - ‖1-(a/b)^3*c‖^2| ≤
      4*‖1-a/b‖^2 + 6*‖1-a/b‖*‖1-a*c/b^2‖ := by
  have h := norm_ne_zero_iff.mp (hb.trans_ne one_ne_zero)
  have hp : ‖a/b‖ = 1 := by simp [ha,hb]
  have hu : ‖(a/b)^3*c‖ = 1 := by rw [norm_mul,norm_pow,hp,hc]; norm_num
  have he := congrArg norm (defect a b c h)
  rw [norm_mul,hp,one_mul,norm_mul,hb,one_mul] at he
  have hh := (he.le.trans (norm_add_le _ _))
  rw [norm_pow,norm_mul,norm_sub_rev (a*c/b^2)] at hh
  have hk := mul_le_mul_of_nonneg_left (triple (a/b) hp) (norm_nonneg (1-a*c/b^2))
  have ht : ‖1-a/b‖ ≤ 2 := by linarith only [norm_sub_le (1:ℂ) (a/b),hp,norm_one (α := ℂ)]
  rw [modulus ha,modulus hb,modulus hc,modulus hu,
    show 3*(2-2*a.re)-3*(2-2*b.re)+(2-2*c.re)-(2-2*((a/b)^3*c).re) =
      (-2:ℝ)*(3*a-3*b+c-(a/b)^3*c).re by
      simp [Complex.mul_re]; ring,
    abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [Complex.abs_re_le_norm (3*a-3*b+c-(a/b)^3*c),hh,hk,
    mul_le_mul_of_nonneg_right ht (sq_nonneg ‖1-a/b‖)]

private lemma cauchy {f g : Ω → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫ y, ‖f y‖*‖g y‖ ∂ν ≤ lpNorm f 2 ν * lpNorm g 2 ν := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) Real.HolderConjugate.two_two
    (f := fun y => ‖f y‖) (g := fun y => ‖g y‖)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa using hf.norm) (by simpa using hg.norm)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow,← Clock.second_norm hf,
    ← Clock.second_norm hg,Real.sqrt_sq lpNorm_nonneg] at h
  exact h

/-- Taking a linear combination of the measured heights costs a quadratic
error in the first ratio and a product of the two errors. -/
theorem combine (ha : UnitPhase ν A) (hb : UnitPhase ν B) (hc : UnitPhase ν C)
    {e₁ e₂ : ℝ}
    (h₁ : lpNorm (1-A/B) 2 ν ≤ e₁)
    (h₂ : lpNorm (1-A*C/B^2) 2 ν ≤ e₂) :
    |3*lpNorm (1-A) 2 ν ^ 2 - 3*lpNorm (1-B) 2 ν ^ 2 + lpNorm (1-C) 2 ν ^ 2 -
      lpNorm (1-(A/B)^3*C) 2 ν ^ 2| ≤ 4*e₁^2 + 6*e₁*e₂ := by
  let p := A/B
  let q := A*C/B^2
  let w := (A/B)^3*C
  have hp : UnitPhase ν p := ha.div hb
  have hq : UnitPhase ν q := (ha.mul hc).div (hb.pow 2)
  have hw : UnitPhase ν w := (hp.pow 3).mul hc
  let cost := fun X : Ω → ℂ => fun y => ‖(1-X) y‖^2
  have hi {X : Ω → ℂ} (hX : UnitPhase ν X) : Integrable (cost X) ν :=
    (memLp_two_iff_integrable_sq_norm hX.finite.aestronglyMeasurable).mp hX.finite
  let mix := fun y => ‖(1-p) y‖ * ‖(1-q) y‖
  have hm : Integrable mix ν := hp.finite.norm.integrable_mul hq.finite.norm
  let f := fun y => 3*cost A y - 3*cost B y + cost C y - cost w y
  have hfi : Integrable f ν :=
    ((((hi ha).const_mul 3).sub ((hi hb).const_mul 3)).add (hi hc)).sub (hi hw)
  have hf : (∫ y, f y ∂ν) = 3*lpNorm (1-A) 2 ν ^ 2 - 3*lpNorm (1-B) 2 ν ^ 2 +
      lpNorm (1-C) 2 ν ^ 2 - lpNorm (1-w) 2 ν ^ 2 := by
    have hAB : Integrable (fun y => 3*cost A y - 3*cost B y) ν :=
      ((hi ha).const_mul 3).sub ((hi hb).const_mul 3)
    have hABC : Integrable (fun y => 3*cost A y - 3*cost B y + cost C y) ν := hAB.add (hi hc)
    unfold f
    rw [integral_sub hABC (hi hw), integral_add hAB (hi hc),
      integral_sub ((hi ha).const_mul 3) ((hi hb).const_mul 3),
      integral_const_mul, integral_const_mul, Clock.second_norm ha.finite, Clock.second_norm hb.finite,
      Clock.second_norm hc.finite, Clock.second_norm hw.finite]
  have hpoint : ∀ y, |f y| ≤ 4*cost p y + 6*mix y := by
    intro y
    simpa only [f,cost,w,p,q,mix,Pi.sub_apply,Pi.div_apply,Pi.one_apply,Pi.pow_apply,
      Pi.mul_apply,mul_assoc] using combine_point (ha.unit y) (hb.unit y) (hc.unit y)
  have hi₁ := integral_mono hfi.abs (((hi hp).const_mul 4).add (hm.const_mul 6)) hpoint
  change |3*lpNorm (1-A) 2 ν ^ 2 - 3*lpNorm (1-B) 2 ν ^ 2 +
      lpNorm (1-C) 2 ν ^ 2 - lpNorm (1-w) 2 ν ^ 2| ≤ _
  rw [← hf]
  refine abs_integral_le_integral_abs.trans (hi₁.trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add ((hi hp).const_mul 4) (hm.const_mul 6),integral_const_mul,integral_const_mul]
  have h₀ : 0 ≤ e₁ := le_trans lpNorm_nonneg h₁
  have hcost : (∫ y, cost p y ∂ν) ≤ e₁^2 := by
    unfold cost
    rw [← Clock.second_norm hp.finite]
    exact pow_le_pow_left₀ lpNorm_nonneg h₁ 2
  have hm' : (∫ y, mix y ∂ν) ≤ e₁*e₂ :=
    (cauchy hp.finite hq.finite).trans (mul_le_mul h₁ h₂ lpNorm_nonneg h₀)
  linarith only [hcost,hm']

end UnitPhase

namespace Clock

/-- The two lengths of a rectangle whose mean is the inverse cube of the step. -/
def left (u x : ℝ) := (1+x*u/2)/u^3
def right (u x : ℝ) := (1-x*u/2)/u^3

def rectangle (D : Cut Ω) (u x : ℝ) :=
  u^2 * (left u x + right u x - 2*covariance D (left u x) (right u x))

def centre (D : Cut Ω) (b u x : ℝ) (y : Ω) : ℂ :=
  phase ((D.p (b+u/2) y - D.p (b-u/2) y)/u -
    x/2 * (D.p (b+u/2) y + D.p (b-u/2) y))

private lemma single_phase (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : UnitCost D) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    UnitPhase D.ν (fun y => phase (t * D.p b y)) := by
  have hv : Measurable (fun y => phase (t*D.p b y)) :=
    (measurable_const.mul ((hm b).const_mul t).complex_ofReal).cexp
  refine ⟨hv,fun y => Complex.norm_exp_I_mul_ofReal _,?_⟩
  apply (memLp_two_iff_integrable_sq_norm (measurable_const.sub hv).aestronglyMeasurable).mpr
  exact Integrable.of_integral_ne_zero ((single hm hs hc b ht).trans_ne ht.ne')

private lemma times (hu : 0 < u) (hx : 0 ≤ x) (hx' : x*u < 2) :
    0 < left u x ∧ 0 < right u x := by
  unfold left right
  have : 0 < 1-x*u/2 := by linarith
  constructor <;> positivity

private lemma exponents (hu : 0 < u) (s t : ℝ) :
    right u x * (u^2*t) - left u x * (u^2*s) = (t-s)/u - x/2*(t+s) := by
  unfold left right
  field_simp
  ring

theorem centre_unit (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : UnitCost D) (b : ℝ) (hu : 0 < u) (hx : 0 ≤ x) (hx' : x*u < 2) :
    UnitPhase D.ν (centre D b u x) := by
  have ht := times hu hx hx'
  have hp := single_phase hm hs hc (b+u/2) (mul_pos ht.2 (pow_pos hu 2))
  have hq := single_phase hm hs hc (b-u/2) (mul_pos ht.1 (pow_pos hu 2))
  convert hp.div hq using 1
  funext y
  simp only [Pi.div_apply,centre,mul_assoc,← exponents (x := x) hu]
  rw [phase,phase,phase,Complex.ofReal_sub,mul_sub,Complex.exp_sub]

theorem rectangle_eq (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : UnitCost D) (b : ℝ) (hu : 0 < u) (hx : 0 ≤ x) (hx' : x*u < 2) :
    rectangle D u x = lpNorm (1-centre D b u x) 2 D.ν ^ 2 := by
  let f := fun z : ℝ × ℝ => ‖phase (left u x*z.1)-phase (right u x*z.2)‖^2
  let X := fun y => (D.p 0 y,D.p 1 y)
  let Y := fun y => (u^2*D.p (b-u/2) y,u^2*D.p (b-u/2+u*1) y)
  have hX : Measurable X := (hm _).prodMk (hm _)
  have hY : Measurable Y := ((hm _).const_mul _).prodMk ((hm _).const_mul _)
  have hF : Measurable f := by unfold f phase; fun_prop
  have he : D.ν.map Y = ENNReal.ofReal (u^2) • D.ν.map X :=
    hs _ _ _ hu zero_lt_one le_rfl
  have hi := integral_map (μ := D.ν) hY.aemeasurable hF.aestronglyMeasurable
  rw [he,integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,
    integral_map hX.aemeasurable hF.aestronglyMeasurable] at hi
  have ht := times hu hx hx'
  have hp := single_phase hm hs hc 0 ht.1
  have hq := single_phase hm hs hc 1 ht.2
  have hj := hq.finite.sub hp.finite
  rw [sub_sub_sub_cancel_left] at hj
  have hk := (memLp_two_iff_integrable_sq_norm hj.aestronglyMeasurable).mp hj
  have hh := overlap hm hs hc ht.1 ht.2 hk
  rw [rectangle,hh,second_norm (centre_unit hm hs hc b hu hx hx').finite]
  change u^2 * (∫ y, f (X y) ∂D.ν) = _
  rw [hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [f,Y,Pi.sub_apply,Pi.one_apply,show b-u/2+u*1 = b+u/2 by ring]
  rw [phase_sub,exponents hu,centre]

end Clock

end Kpz.Profile.UniformColour.Certificate

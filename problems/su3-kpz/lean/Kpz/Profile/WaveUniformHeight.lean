module

public import Kpz.Profile.WaveUniformDilation
public import Kpz.Profile.WaveUniformFixed

/-!
# Recovering the height from a covariance at finite lengths

Both momentum arguments can be rescaled together. The measure
changes by the square of the scale, so normalization at one
argument and unit length suffices for every positive length.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Clock

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {d h M a t s x ε : ℝ}

def covariance (D : Cut Ω) (t s : ℝ) :=
  ∫ y, ((1 - phase (t * D.p 0 y)) * conj (1 - phase (s * D.p 1 y))).re ∂D.ν

def finiteHeight (D : Cut Ω) (h x : ℝ) :=
  let L := (h⁻¹)^3
  let w := L^(2/3 : ℝ)
  (2*L + |x| *w - 2*covariance D (L + |x| *w) L)/w

/-- Normalization of a single momentum at a single length. -/
def UnitCost (D : Cut Ω) : Prop :=
  (∫ y, ‖1-phase (D.p 0 y)‖^2 ∂D.ν) = 1

lemma single (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : UnitCost D) (b : ℝ) (ht : 0 < t) :
    (∫ y, ‖1-phase (t*D.p b y)‖^2 ∂D.ν) = t := by
  let f := fun w : ℝ × ℝ => ‖1-phase w.1‖^2
  let Y := fun y => ((√t)^2*D.p b y,(√t)^2*D.p (b+√t*1) y)
  let X := fun y => (D.p 0 y,D.p 1 y)
  have hY : Measurable Y := ((hm _).const_mul _).prodMk ((hm _).const_mul _)
  have hX : Measurable X := (hm _).prodMk (hm _)
  have hF : Measurable f := by unfold f phase; fun_prop
  have ht' : D.ν.map Y = ENNReal.ofReal ((√t)^2) • D.ν.map X :=
    hs _ _ _ (by positivity) zero_lt_one le_rfl
  have hi := integral_map (μ := D.ν) hY.aemeasurable hF.aestronglyMeasurable
  rw [ht',integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,
    integral_map hX.aemeasurable hF.aestronglyMeasurable] at hi
  unfold X Y f at hi
  unfold UnitCost at hc
  simp only [Real.sq_sqrt ht.le,hc,mul_one] at hi
  exact hi.symm

private lemma cross (z w : ℂ) : 2*((1-z)*conj (1-w)).re =
    ‖1-z‖^2+‖1-w‖^2-‖z-w‖^2 := by
  have h := Complex.normSq_sub (1-z) (1-w)
  rw [sub_sub_sub_cancel_left,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_sub_rev w z] at h
  linarith only [h]

lemma overlap (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : UnitCost D) (ht : 0 < t) (hu : 0 < s)
    (hi : Integrable (fun y => ‖phase (t*D.p 0 y) - phase (s*D.p 1 y)‖^2) D.ν) :
    t+s-2*covariance D t s = ∫ y, ‖phase (t*D.p 0 y)-phase (s*D.p 1 y)‖^2 ∂D.ν := by
  have h₁ := single hm hs hc 0 ht
  have h₂ := single hm hs hc 1 hu
  have h₁' := Integrable.of_integral_ne_zero (h₁.trans_ne ht.ne')
  have h₂' := Integrable.of_integral_ne_zero (h₂.trans_ne hu.ne')
  unfold covariance
  rw [← integral_const_mul]
  simp_rw [cross]
  have h₃ : Integrable (fun y => ‖1-phase (t*D.p 0 y)‖^2 +
      ‖1-phase (s*D.p 1 y)‖^2) D.ν := h₁'.add h₂'
  rw [integral_sub h₃ hi,integral_add h₁' h₂',h₁,h₂]
  ring

private lemma diagonal (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : UnitCost D) (hf : D.Finite) (hh : 0 < h) (hu : h ≤ 1) (x : ℝ) :
    let a := h⁻¹
    2*a^3+|x| *a^2-2*covariance D (a^3+|x| *a^2) (a^3) = (a*D.norm h |x|)^2 := by
  intro a
  have hp : 0 < a := by positivity
  let t := a^3 + |x| *a^2
  let s := a^3
  let g := fun y => phase (t*D.p 0 y) - phase (s*D.p 1 y)
  let Y := fun y => (a^2 * D.p 0 y, a^2 * D.p (0+a*h) y)
  let f := fun w : ℝ × ℝ => phase (|x| *w.1) - phase ((w.2-w.1)/h)
  have h₁ : MemLp (f ∘ Y) 2 D.ν ∧ lpNorm (f ∘ Y) 2 D.ν = a*D.norm h |x| :=
    transported hp hm hs hf 0 |x| hh hu
  have h₂ : ∀ y, ‖g y‖^2 = ‖(f ∘ Y) y‖^2 := by
    intro y
    simp only [g,Y,f,Function.comp_apply,zero_add,show a*h = 1 from inv_mul_cancel₀ hh.ne']
    rw [phase_sub,phase_sub]
    congr 4
    unfold t s a
    field_simp
    ring
  have hi : Integrable (fun y => ‖g y‖^2) D.ν := by
    simp_rw [h₂]
    exact (memLp_two_iff_integrable_sq_norm h₁.1.aestronglyMeasurable).mp h₁.1
  have ht : 0 < t := by unfold t; positivity
  have hb := overlap hm hs hc ht (pow_pos hp 3) hi
  change t+s-2*covariance D t s = ∫ y, ‖g y‖^2 ∂D.ν at hb
  simp_rw [h₂] at hb
  rw [← second_norm h₁.1,h₁.2] at hb
  unfold s t at hb
  linarith only [hb]

theorem finiteHeight_eq (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : UnitCost D) (hf : D.Finite) (hh : 0 < h) (hu : h ≤ 1) (x : ℝ) :
    finiteHeight D h x = D.norm h |x| ^ 2 := by
  have hw : ((h⁻¹)^3)^(2/3:ℝ) = (h⁻¹)^2 := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  unfold finiteHeight
  dsimp only
  rw [hw,diagonal hm hs hc hf hh hu x,mul_pow]
  field_simp

theorem Data.height (H : Data D d) (hf : D.Finite) (hm : ∀ t, Measurable (D.p t))
    (hs : ScaleLaw D) (hc : UnitCost D) (hd : 2 ≤ d)
    (hh : 0 < h) (hu : h ≤ 1/(16*d)) (hM : 1 ≤ M) (hb : h*√M ≤ 1/4)
    (ha : 0 < a) (ha' : a ≤ h) :
    (⨆ x : ℝ, |finiteHeight D a x - D.limitNorm |x| ^ 2|) ≤ 4*costBound d h M := by
  have hp : 0 < d := by linarith only [hd]
  have ht : h ≤ 1 := hu.trans ((div_le_one (by positivity)).mpr (by linarith only [hd]))
  refine ciSup_le fun x => ?_
  rw [finiteHeight_eq hm hs hc hf ha (ha'.trans ht),abs_sub_comm]
  exact H.profile hf hd hh hu hM hb ha ha' |x|

theorem Data.height_tolerance (H : Data D d) (hf : D.Finite)
    (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D) (hc : UnitCost D) (hd : 2 ≤ d)
    (he : 0 < ε) (hu : ε ≤ 1) :
    (⨆ x : ℝ, |finiteHeight D (stepSize d ε) x - D.limitNorm |x| ^ 2|) < ε := by
  obtain ⟨hh,ht,hM,hz⟩ := stepSize_valid hd he hu
  exact (H.height hf hm hs hc hd hh ht hM hz hh le_rfl).trans_lt (stepSize_error hd he hu)

theorem Data.height_four (H : Data D d) (hf : D.Finite)
    (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D) (hc : UnitCost D)
    (hd : 2 ≤ d) (hu : d ≤ 4) :
    (⨆ x : ℝ, |finiteHeight D (5/(10^36*d)) x - D.limitNorm |x| ^ 2|) < 1/10^6 := by
  obtain ⟨hh,ht,hz⟩ := four_valid hd
  exact (H.height hf hm hs hc hd hh ht (by norm_num) hz hh le_rfl).trans_lt (four_error hd hu)

end Clock

end Kpz.Profile.UniformColour.Certificate

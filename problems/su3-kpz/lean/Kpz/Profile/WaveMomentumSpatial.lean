module

public import Kpz.Profile.WaveMomentumTest
public import Kpz.Profile.WaveMomentumLoss
public import Kpz.Profile.WaveUniformHeight

/-!
# From a one-time packet test to a spatial potential

A hypothetical cosine profile gives the mean of each translated
squared chord. The cost of one spatial increment is its length.
Integrating this last identity against the proposed spatial density
expresses the limit norm as a mean distance.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Clock

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {P : Packet Ω}
  {M : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {C a : ℝ}

lemma single_abs (hm : ∀ u, Measurable (D.p u)) (hs : ScaleLaw D) (hc : UnitCost D) (t : ℝ) :
    Integrable (fun r => ‖1-phase (t*D.p 0 r)‖^2) D.ν ∧
    (∫ r, ‖1-phase (t*D.p 0 r)‖^2 ∂D.ν) = |t| := by
  rcases eq_or_ne t 0 with rfl|ht
  · simp [phase]
  have h := single hm hs hc 0 (abs_pos.mpr ht)
  have he : (fun r => ‖1-phase (t*D.p 0 r)‖^2) =
      (fun r => ‖1-phase (|t| *D.p 0 r)‖^2) := by
    funext r
    rcases abs_cases t with ⟨h,_⟩|⟨h,_⟩
    · rw [h]
    rw [h,← show phase 0 = 1 by simp [phase],chord,chord]
    simp only [zero_sub,cos_neg,neg_mul]
  rw [he]
  exact ⟨Integrable.of_integral_ne_zero (h.trans_ne (abs_pos.mpr ht).ne'),h⟩

private lemma average_single (hw : Shape w) (x a k : ℝ) :
    (∫ y, ‖1-phase ((a*y-x)*k)‖^2 * w y) =
      loss (x*k) (cosine w (a*k) : ℂ) := by
  have hi : Integrable (fun y => sin ((a*k)*y)*w y) :=
    hw.integrable.bdd_mul (c:=1) (by fun_prop) (.of_forall fun _ => by
      rw [Real.norm_eq_abs]; exact abs_sin_le_one _)
  have hz : (∫ y, sin ((a*k)*y)*w y) = 0 := by
    have h := integral_neg_eq_self (fun y => sin ((a*k)*y)*w y) volume
    simp only [mul_neg,sin_neg,hw.even _,neg_mul,integral_neg] at h
    linarith only [h]
  have he (y : ℝ) : ‖1-phase ((a*y-x)*k)‖^2 * w y =
      (2*w y - 2*cos (x*k)*(cos ((a*k)*y)*w y)) -
        2*sin (x*k)*(sin ((a*k)*y)*w y) := by
    rw [← show phase 0 = 1 by simp [phase],chord,zero_sub,cos_neg,
      show (a*y-x)*k = a*k*y-x*k by ring,cos_sub]
    ring
  have hj := (cosine_integrable hw.integrable (a*k)).const_mul (2*cos (x*k))
  have hl : Integrable (fun y => 2*w y - 2*cos (x*k)*(cos ((a*k)*y)*w y)) :=
    (hw.integrable.const_mul _).sub hj
  simp_rw [he]
  rw [integral_sub hl (hi.const_mul _),integral_sub (hw.integrable.const_mul _) hj,
    integral_const_mul,integral_const_mul,integral_const_mul,hw.mass,hz,loss_real,cosine]
  ring

theorem potential_formula [SFinite D.ν] (hm : ∀ u, Measurable (D.p u))
    (hs : ScaleLaw D) (hc : UnitCost D)
    (hw : Shape w) (hn : ∀ y, 0 ≤ w y) (hi : Integrable (fun y => |y| * w y)) (a x : ℝ) :
    Integrable (fun r => loss (x*D.p 0 r) (cosine w (a*D.p 0 r) : ℂ)) D.ν ∧
    (∫ r, loss (x*D.p 0 r) (cosine w (a*D.p 0 r) : ℂ) ∂D.ν) = potential w a x := by
  let F := fun y r => ‖1-phase ((a*y-x)*D.p 0 r)‖^2 * w y
  have h₀ (y r) : 0 ≤ F y r := mul_nonneg (sq_nonneg _) (hn y)
  have h₁ (y : ℝ) : (∫ r, F y r ∂D.ν) = |a*y-x| * w y := by
    unfold F
    rw [integral_mul_const,(single_abs hm hs hc _).2]
  have hp := hm 0
  have hq := hw.continuous
  have h₂ (y : ℝ) : Integrable (F y) D.ν :=
    (single_abs hm hs hc (a*y-x)).1.mul_const (w y)
  have hj : Integrable (Function.uncurry F) (volume.prod D.ν) := by
    apply (integrable_prod_iff (by dsimp only [F,Function.uncurry,phase]; fun_prop)).mpr
    refine ⟨.of_forall h₂,
      (potential_integrable hn hw.integrable hi a x).congr (.of_forall fun y => ?_)⟩
    simp only [Function.uncurry,Real.norm_of_nonneg (h₀ _ _),h₁]
  simp_rw [← average_single hw]
  refine ⟨hj.integral_prod_right,?_⟩
  change (∫ r, ∫ y, F y r ∂volume ∂D.ν) = _
  rw [← integral_integral_swap hj]
  simp_rw [h₁]
  rfl

theorem potential_of_single [SFinite D.ν] (hm : ∀ u, Measurable (D.p u))
    (hs : ScaleLaw D) (hc : UnitCost D)
    (hw : Shape w) (hn : ∀ y, 0 ≤ w y) (hi : Integrable (fun y => |y| * w y)) (a x : ℝ) :
    (∫ r, loss (x*D.p 0 r) (cosine w (a*D.p 0 r) : ℂ) ∂D.ν) = potential w a x := by
  exact (potential_formula hm hs hc hw hn hi a x).2

namespace Packet

theorem OneTime.height (h : P.OneTime M)
    (hm : ∀ᶠ N in atTop, Measurable (M N))
    (hb : ∀ᶠ N in atTop, ∀ k, |M N k| ≤ 1+C*k^2)
    (hw : Shape w) (hn : ∀ y, 0 ≤ w y) (hi : Integrable (fun y => |y| * w y))
    (he : ∀ᵐ k ∂packetMeasure, Tendsto (fun N => M N k) atTop (𝓝 (cosine w (a*k))))
    (hf : P.toCut.Finite) (hs : ScaleLaw P.toCut) (hc : UnitCost P.toCut) (x : ℝ) :
    P.toCut.limitNorm x ^ 2 = potential w a x := by
  have h₁ : Measurable (fun y => phase (P.ω y)) := by
    have hv := P.frequency
    unfold phase
    fun_prop
  have h₂ : Measurable (fun y => (cosine w (a*P.p 0 y) : ℂ)) :=
    ((cosine_measurable hw).comp ((P.momentum 0).const_mul a)).complex_ofReal
  have h₃ (y : Ω) : ‖(cosine w (a*P.p 0 y) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact cosine_abs hw hn _
  have heq := error_eq (P := P) h₁ (fun _ => (Complex.norm_exp_I_mul_ofReal _).le)
    h₂ h₃ (h.test hm hb hw he) x
  have : SFinite P.toCut.ν := by dsimp only [toCut]; infer_instance
  rw [Cut.limitNorm,second_norm (hf.1 x),← potential_of_single
    (D:=P.toCut) P.momentum hs hc hw hn hi a x]
  simp_rw [loss_phase] at heq
  exact heq

end Packet

end Kpz.Profile.UniformColour.Certificate.Clock

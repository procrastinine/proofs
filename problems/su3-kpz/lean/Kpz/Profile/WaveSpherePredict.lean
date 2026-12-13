import Kpz.Profile.WaveSphereEnergy
import Kpz.Profile.WaveSphereRegression

/-!
# A conditional estimate before the next coarse step

Each angular term has conditional mean zero. This leaves the fourth
moment bound to control the increase of the error energy.
-/

noncomputable section

open Real Matrix Filter Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator ProbabilityTheory

namespace Kpz.Profile.Sphere

open Steps Kpz.Profile.Sphere.Dyadic

namespace Steps

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {h : ℝ}

lemma energy_continuous (h : ℝ) :
    Continuous (fun p : Mat ι × Mat ι => energy h p.1 p.2) :=
  (continuous_hn_sq (continuous_fst.sub continuous_snd)).add
    (continuous_const.mul (continuous_hn_sq continuous_snd))

def angularMap (C : Clifford n) (h : ℝ) (F P : Mat C.I) (a b : ℂ) (u : Vec n) :
    Vec n →L[ℝ] ℝ :=
  (IsLinearMap.mk' _ (angular_linear (h := h) C F P a b u)).toContinuousLinearMap

lemma angularMap_apply (C : Clifford n) (F P : Mat C.I) (a b : ℂ) (u v : Vec n) :
    angularMap C h F P a b u v = angular C h F P a b u v := rfl

lemma angular_continuous (C : Clifford n) (h : ℝ) (a b : ℂ) :
    Continuous (fun p : (Mat C.I × Mat C.I) × Vec n =>
      angularMap C h p.1.1 p.1.2 a b p.2) := by
  rw [continuous_clm_apply]
  intro v
  have hc : Continuous C.G := C.G.continuous_of_finiteDimensional
  simp only [angularMap_apply,angular,Casimir.pair,skew,Clifford.edge]
  fun_prop

end Steps

namespace Path
namespace Radial

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ mΩ} {n : ℕ} {X : Path Ω n} {H s t h : ℝ} {A : Set Ω}
  {C : Clifford n} {F P : Ω → Mat C.I} {q : ℂ}

lemma angular_zero (hX : X.Radial μ ℱ H)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t-s ≤ 1)
    (hF : CompactObservable (ℱ s) F) (hP : CompactObservable (ℱ s) P)
    (hA : MeasurableSet[ℱ s] A) (a b : ℂ) :
    let Y := fun ω => angular C h (F ω) (P ω) a b (X.x s ω) (X.x t ω)
    Integrable Y μ ∧ (∫ ω in A, Y ω ∂μ) = 0 := by
  intro Y
  let J := fun ω => angularMap C h (F ω) (P ω) a b (X.x s ω)
  have hj : CompactObservable (ℱ s) J :=
    ((hF.prod hP).prod (hX.obs hs)).map (angular_continuous C h a b)
  have hi : CompactObservable mΩ Y :=
    ((hj.mono (ℱ.le _)).prod ((hX.obs (hs.trans hst)).mono (ℱ.le _))).map
      (show Continuous (fun p : (Vec n →L[ℝ] ℝ) × Vec n => p.1 p.2)
        from continuous_fst.clm_apply continuous_snd)
  refine ⟨hi.integrable μ,?_⟩
  obtain ⟨r,_,he⟩ := hX.test_mean hs hst ht hj hA
  have hz : (fun ω => J ω (X.x s ω)) = fun _ => (0:ℝ) :=
    funext fun _ => angular_self _ _ _ _ _ _
  rw [hz] at he
  simpa only [J,Y,angularMap_apply,integral_zero,mul_zero] using he

set_option maxHeartbeats 600000 in
lemma drift_zero (hX : X.Radial μ ℱ H) {b : ℝ}
    (hs : 0 ≤ s) (hb : s ≤ b) (ht : b ≤ t) (hh : t-s ≤ 1)
    (hF : CompactObservable (ℱ s) F) (hP : CompactObservable (ℱ s) P)
    (hA : MeasurableSet[ℱ s] A) :
    let Y := fun ω => drift C h (F ω) (P ω) q (X.x s ω) (X.x b ω) (X.x t ω)
    Integrable Y μ ∧ (∫ ω in A, Y ω ∂μ) = 0 := by
  intro Y
  have h₁ := hX.angular_zero (h := h) hs (hb.trans ht) hh hF hP hA (Steps.alpha q) (-Steps.beta q)
  have h₂ := hX.angular_zero (h := h) hs hb (by linarith) hF hP hA 0 (Steps.beta q)
  have h₃ := hX.angular_zero (h := h) (hs.trans hb) ht (by linarith)
    (hF.mono (ℱ.mono hb)) (hP.mono (ℱ.mono hb)) (ℱ.mono hb _ hA) 0 (Steps.beta q)
  refine ⟨(h₁.1.add h₂.1).add h₃.1,?_⟩
  exact (integral_add' (h₁.1.add h₂.1).integrableOn h₃.1.integrableOn).trans (by
    rw [integral_add' h₁.1.integrableOn h₂.1.integrableOn,h₁.2,h₂.2,h₃.2,add_zero,add_zero])

def growthRate (H : ℝ) := 10^29 * (1 + 3*H)

omit [IsProbabilityMeasure μ] in
lemma growthRate_nonneg (hX : X.Radial μ ℱ H) : 0 ≤ growthRate H := by
  have := hX.positive
  unfold growthRate
  positivity

set_option maxHeartbeats 600000 in
/-- The event may be chosen using the entire past up to the start
of the coarse interval. -/
theorem predict (hX : X.Radial μ ℱ H) {b : ℝ}
    (hs : 0 ≤ s) (hb : s ≤ b) (ht : b ≤ t) (he : t-s ≤ h)
    (hh : 0 < h) (hu : h ≤ 1) (hq : ‖q-1‖ ≤ 14)
    (hF : CompactObservable (ℱ s) F) (hP : CompactObservable (ℱ s) P)
    (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, energy h
      (small C (X.x b ω) (X.x t ω) q * (small C (X.x s ω) (X.x b ω) q * F ω))
      (small C (X.x s ω) (X.x t ω) q * P ω) ∂μ) ≤
      (1 + growthRate H*h) * (∫ ω in A, energy h (F ω) (P ω) ∂μ) := by
  let W := fun ω => energy h (F ω) (P ω)
  let D := fun ω => width (X.x s ω) (X.x b ω) (X.x t ω)
  let J := fun ω => drift C h (F ω) (P ω) q (X.x s ω) (X.x b ω) (X.x t ω)
  have hw : CompactObservable (ℱ s) W := (hF.prod hP).map (energy_continuous h)
  have hi : Integrable W μ := (hw.mono (ℱ.le _)).integrable μ
  have hj := hX.drift_zero (h := h) (q := q) hs hb ht (he.trans hu) hF hP hA
  have hz := hX.weighted_width hs hb ht he hu hw (fun _ => energy_nonneg hh.le _ _) hA
  have i₁ := hi.const_mul (1+10^29*h)
  have i₂ := hz.1.const_mul (10^29/h)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => energy_nonneg hh.le _ _)
    (((i₁.add hj.1).add i₂).integrableOn) (Eventually.of_forall fun ω => ?_)).trans ?_
  · exact (growth C (F ω) (P ω) (X.unit s ω) (X.unit b ω) (X.unit t ω) hq hh).trans
      (le_of_eq (by
        change W ω + J ω + 10^29 * (h + D ω^4/h) * W ω =
          (1+10^29*h)*W ω + J ω + 10^29/h*(W ω * D ω^4)
        ring))
  rw [integral_add' (i₁.add hj.1).integrableOn i₂.integrableOn,
      integral_add' i₁.integrableOn hj.1.integrableOn,hj.2,add_zero,
      integral_const_mul,integral_const_mul]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hz.2 (by positivity :
    0 ≤ 10^29/h)) _).trans (le_of_eq ?_)
  change (1+10^29*h)*(∫ ω in A, W ω ∂μ) +
    10^29/h*((∫ ω in A, W ω ∂μ)*(3*H*h^2)) =
    (1+growthRate H*h)*(∫ ω in A, W ω ∂μ)
  unfold growthRate
  field_simp
  ring

end Radial
end Path
end Kpz.Profile.Sphere

import Kpz.Transport.ScalarSupport
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Dependence of the scalar measures on positive frequencies -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction Interval
namespace Kpz.Transport.Scalar

private lemma finite_band_pos (p a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hp : p ≠ -1) :
    IsFiniteMeasure (band p a b) := ⟨by rw [band_univ ha.le hab (Or.inr ⟨ha,hp⟩)]; finiteness⟩

private lemma finite_smul {μ : Measure ℝ} [IsFiniteMeasure μ] (t : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal t • μ) := ⟨by rw [Measure.smul_apply,smul_eq_mul]; finiteness⟩

private def reflected (f : ℝ →ᵇ ℝ) := f + f.compContinuous ⟨fun w => -w,continuous_neg⟩

private lemma integral_symmetrize (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ →ᵇ ℝ) :
    ∫ w, f w ∂symm μ = ∫ w, reflected f w ∂μ := by
  rw [symm,integral_add_measure (f.integrable _) (f.integrable _),
    integral_map measurable_neg.aemeasurable f.continuous.aestronglyMeasurable]
  exact (integral_add (f.integrable μ) ((f.compContinuous ⟨fun w => -w,continuous_neg⟩).integrable μ)).symm

def bandValue (p a b : ℝ) (f : ℝ →ᵇ ℝ) := ∫ w, f w ∂band p a b

private lemma tendsto_bandValue {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {a₀ b₀ p : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) (h₀ : 0 < a₀) (hab₀ : a₀ ≤ b₀)
    (hab : ∀ᶠ i in l, a i ≤ b i) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun i => bandValue p (a i) (b i) f) l (𝓝 (bandValue p a₀ b₀ f)) := by
  let c := a₀/2
  have hc : 0 < c := by dsimp [c]; positivity
  let g := fun w : ℝ => (max c w)^p * f w
  have hg : Continuous g := by
    apply Continuous.mul _ f.continuous
    apply Continuous.rpow_const (continuous_const.max continuous_id)
    intro w; exact Or.inl (hc.trans_le (le_max_left c w)).ne'
  let P := fun z : ℝ => ∫ w in (0:ℝ)..z, g w
  have hP : Continuous P := intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable _ _) _
  have eqP {A B : ℝ} (hA : c ≤ A) (hAB : A ≤ B) : bandValue p A B f = P B-P A := by
    rw [show P B-P A = ∫ w in A..B, g w from intervalIntegral.integral_interval_sub_left
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),intervalIntegral.integral_of_le hAB,
      bandValue,band,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro w hw
    have hw' := hA.trans hw.1.le
    change (ENNReal.ofReal (w^p)).toReal • f w = g w
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (hc.le.trans hw') _),smul_eq_mul]
    simp [g,max_eq_right hw']
  rw [eqP (by dsimp [c]; linarith) hab₀]
  apply ((hP.continuousAt.tendsto.comp hb).sub (hP.continuousAt.tendsto.comp ha)).congr'
  filter_upwards [ha.eventually_const_le (show c < a₀ by dsimp [c]; linarith),hab] with i hi hi'
  exact (eqP hi hi').symm

private def positive (x y : ℝ) := positiveCurrent (x^6) (x^9) (y^3) (amplitude x y) (beta x y)

private lemma positive_formula {x y : ℝ} (h : Parameters x y) (f : ℝ →ᵇ ℝ) :
    ∫ w, f w ∂positive x y =
      beta x y / 2 * f (x^9/y^3) + (128*(y^3)^3*x^6) * f (16*x^9*(y^3)^3) +
      amplitude x y * bandValue (-(1/3:ℝ)) (x^9*y^3) (x^6) f +
      (2/3) * bandValue (-(1/3:ℝ)) (x^6) 1 f := by
  have hx := h.x_pos; have hy := h.y_pos
  have := finite_band_pos (-(1/3:ℝ)) _ _ (by positivity : 0 < x^9*y^3) h.cut_le (by norm_num)
  have := finite_band_pos (-(1/3:ℝ)) _ _ (by positivity : 0 < x^6) (pow_le_one₀ hx.le h.x_le) (by norm_num)
  have := finite_smul (μ := Measure.dirac (x^9/y^3)) (beta x y/2)
  have := finite_smul (μ := Measure.dirac (16*x^9*(y^3)^3)) (128*(y^3)^3*x^6)
  have := finite_smul (μ := band (-(1/3:ℝ)) (x^9*y^3) (x^6)) (amplitude x y)
  have := finite_smul (μ := band (-(1/3:ℝ)) (x^6) 1) (2/3)
  unfold positive positiveCurrent
  rw [integral_add_measure (f.integrable _) (f.integrable _),
    integral_add_measure (f.integrable _) (f.integrable _),integral_add_measure (f.integrable _) (f.integrable _)]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul,bandValue,
    ENNReal.toReal_ofReal (by positivity [h.beta_pos] : 0 ≤ beta x y/2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 128*(y^3)^3*x^6),
    ENNReal.toReal_ofReal h.amp_pos.le, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2/3)]

private lemma current_formula {x y : ℝ} (h : Parameters x y) (f : ℝ →ᵇ ℝ) :
    ∫ w, f w ∂I x y =
      beta x y / 2 * reflected f (x^9/y^3) + (128*(y^3)^3*x^6) * reflected f (16*x^9*(y^3)^3) +
      amplitude x y * bandValue (-(1/3:ℝ)) (x^9*y^3) (x^6) (reflected f) +
      (2/3) * bandValue (-(1/3:ℝ)) (x^6) 1 (reflected f) := by
  have : IsFiniteMeasure (I x y) := ⟨by rw [I_univ h]; norm_num⟩
  have : IsFiniteMeasure (positive x y) := ⟨by
    have hu := I_univ h
    change (positive x y + (positive x y).map (fun z => -z)) univ = 2 at hu
    rw [Measure.add_apply] at hu
    calc _ ≤ positive x y univ + ((positive x y).map (fun z => -z)) univ := le_self_add
         _ = 2 := hu
         _ < ∞ := by norm_num⟩
  exact (integral_symmetrize (positive x y) f).trans (positive_formula h _)

set_option maxHeartbeats 900000 in
theorem tendsto_I {ι : Type*} {l : Filter ι} {X Y : ι → ℝ} {x y : ℝ}
    (hX : Tendsto X l (𝓝 x)) (hY : Tendsto Y l (𝓝 y)) (h : Parameters x y)
    (hXY : ∀ᶠ i in l, Parameters (X i) (Y i)) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun i => ∫ w, f w ∂I (X i) (Y i)) l (𝓝 (∫ w, f w ∂I x y)) := by
  have hx := h.x_pos; have hy := h.y_pos
  have hmid := tendsto_bandValue ((hX.pow 9).mul (hY.pow 3)) (hX.pow 6)
    (by positivity : 0 < x^9*y^3) h.cut_le (hXY.mono fun i hi => hi.cut_le) (reflected f) (p := -(1/3:ℝ))
  have hout := tendsto_bandValue (hX.pow 6) tendsto_const_nhds (by positivity : 0 < x^6)
    (pow_le_one₀ hx.le h.x_le) (hXY.mono fun i hi => pow_le_one₀ hi.x_pos.le hi.x_le) (reflected f) (p := -(1/3:ℝ))
  have hsf := (hX.pow 2).div (hY.pow 6) (by positivity)
  have hmidMass := (((hY.pow 4).inv₀ (by positivity)).sub (hX.pow 4)).const_mul (3/2:ℝ)
  have houter := (hX.pow 4).sub (hX.pow 12)
  have hterm := (tendsto_const_nhds (x := (1:ℝ))).sub ((hY.pow 9).inv₀ (by positivity))
  have hsl := (((tendsto_const_nhds (x := (1:ℝ))).sub ((hX.pow 2).mul (hY.pow 2))).const_mul 3).sub
    (hsf.mul hmidMass)
  have hnum := (((tendsto_const_nhds (x := (2:ℝ))).sub (((hX.pow 2).mul (hY.pow 9)).const_mul 256))).sub
    (hsf.mul (hterm.sub houter))
  have hAmp : Tendsto (fun i => amplitude (X i) (Y i)) l (𝓝 (amplitude x y)) :=
    hnum.div hsl h.slope_ne
  have hBeta : Tendsto (fun i => beta (X i) (Y i)) l (𝓝 (beta x y)) := by
    unfold beta slowMass middleMass outerMass
    exact ((hX.pow 6).div (hY.pow 6) (by positivity)).mul
      (((tendsto_const_nhds.sub ((hY.pow 9).inv₀ (by positivity))).sub
        (hAmp.mul ((((hY.pow 4).inv₀ (by positivity)).sub (hX.pow 4)).const_mul (3/2:ℝ)))).sub
        ((hX.pow 4).sub (hX.pow 12)))
  have f₁ := (reflected f).continuous.continuousAt.tendsto.comp ((hX.pow 9).div (hY.pow 3) (by positivity))
  have f₂ := (reflected f).continuous.continuousAt.tendsto.comp (((hX.pow 9).const_mul 16).mul ((hY.pow 3).pow 3))
  rw [current_formula h f]
  apply (((((hBeta.div_const 2).mul f₁).add (((((hY.pow 3).pow 3).const_mul 128).mul (hX.pow 6)).mul f₂)).add
    (hAmp.mul hmid)).add (hout.const_mul (2/3))).congr'
  filter_upwards [hXY] with i hi
  exact (current_formula hi f).symm

end Kpz.Transport.Scalar

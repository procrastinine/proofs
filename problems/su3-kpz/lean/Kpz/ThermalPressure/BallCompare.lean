import Kpz.ThermalPressure.BallPhase

/-!
# Replacing a damped cosine by the cosine of the physical phase

A band approximation with two sets of coefficients is compared with a phase
formed from the momentum and the frequency. The coefficients of the first
set determine a damped cosine. The second set approximates the momentum and
the frequency on balls of momenta, and it differs from the first one by a
factor of the order of the inverse cutoff scale. Divided by the square of
the momentum, the difference of the two cosines has an integral that is
small at the scale of the inverse radius.
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open Kpz.ThermalState.Fusion Kpz.ThermalPressure.Ball
open scoped Topology

namespace Kpz.ThermalPressure

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The estimates for the comparison, with one constant `K`. -/
structure PhaseModel (μ : Measure Ω) (n δ : Ω → ℝ) (G : RowIndex d → Ω → ℂ → ℂ)
    (σ₀ σ₁ θ₀ θ₁ : RowIndex d × ℝ → ℝ) (k ω : Ω → ℝ) (K M r₀ : ℝ) : Prop where
  one : 1 ≤ K
  scale : 2 ≤ M
  radius : 0 < r₀
  small : r₀ ≤ 1/4
  ball : BallBound μ n G K
  mass : ∀ r, 0 < r → μ.real {w | n w ≤ r} ≤ K*r
  pos : ∀ᵐ w ∂μ, 0 < n w
  chord : ∀ w, 2/π*n w ≤ δ w
  factor : Measurable δ
  momentum : Measurable k
  frequency : Measurable ω
  ref₀ : BandBound M K 0 σ₀
  ref₁ : BandBound M K 1 σ₁
  near₀ : BandBound M (K/M) 0 (fun z => θ₀ z - σ₀ z)
  near₁ : BandBound M (K/M) 1 (fun z => θ₁ z - σ₁ z)
  static : ∀ r, 0 < r → r ≤ r₀ →
    IntegrableOn (fun w => |k w + Cut.weighted (rowMeasure d) θ₀ (RowSum.angle G) w|)
      {w | n w ≤ r} μ ∧
    (∫ w in {w | n w ≤ r}, |k w + Cut.weighted (rowMeasure d) θ₀ (RowSum.angle G) w| ∂μ) ≤
      K*M^2*r^3*scaleLog r^14
  time : ∀ r, 0 < r → r ≤ r₀ →
    IntegrableOn (fun w => |ω w - Cut.weighted (rowMeasure d) θ₁ (RowSum.angle G) w|)
      {w | n w ≤ r} μ ∧
    (∫ w in {w | n w ≤ r}, |ω w - Cut.weighted (rowMeasure d) θ₁ (RowSum.angle G) w| ∂μ) ≤
      K*M*r^3*scaleLog r^14

namespace PhaseModel

variable {μ : Measure Ω} [IsFiniteMeasure μ] {n δ : Ω → ℝ} {G : RowIndex d → Ω → ℂ → ℂ}
  {σ₀ σ₁ θ₀ θ₁ : RowIndex d × ℝ → ℝ} {k ω : Ω → ℝ} {K M r₀ X₀ X₁ : ℝ}

/-- The phase of the reference coefficients. -/
def refPhase (G : RowIndex d → Ω → ℂ → ℂ) (σ₀ σ₁ : RowIndex d × ℝ → ℝ) (X₀ X₁ : ℝ) : Ω → ℝ :=
  Cut.weighted (rowMeasure d) (fun z => X₀*σ₀ z + X₁*σ₁ z) (RowSum.angle G)

/-- The loss of the reference coefficients. -/
def refLoss (G : RowIndex d → Ω → ℂ → ℂ) (σ₀ σ₁ : RowIndex d × ℝ → ℝ) (X₀ X₁ : ℝ) : Ω → ℝ :=
  Cut.weighted (rowMeasure d) (fun z => |X₀*σ₀ z + X₁*σ₁ z|) (RowSum.lossAt G)

/-- The size of the errors. -/
def errorSize (M X₀ X₁ : ℝ) : ℝ :=
  |X₀| * M^2 + |X₁| * M + (1+|X₀|+|X₁|/M)^2/M

lemma errorSize_nonneg (hM : 0 < M) : 0 ≤ errorSize M X₀ X₁ := by
  unfold errorSize; positivity

variable (h : PhaseModel μ n δ G σ₀ σ₁ θ₀ θ₁ k ω K M r₀)

omit [IsFiniteMeasure μ] in
include h in
lemma weighted_at {A : ℝ} {j : ℕ} {f : RowIndex d × ℝ → ℝ} (hf : BandBound M A j f) (hA : 0 ≤ A)
    (w : Ω) : Integrable (fun z => f z * RowSum.angle G w z) (rowMeasure d) :=
  integrable_weighted_at (hf.mass h.scale hA).1
    (fun _ => (RowSum.phase_measurable h.ball.measurable).comp measurable_prodMk_left)
    (RowSum.angle_unit h.ball.unit) w

omit [IsFiniteMeasure μ] in
include h in
lemma refPhase_eq (w : Ω) : refPhase G σ₀ σ₁ X₀ X₁ w =
    X₀*Cut.weighted (rowMeasure d) σ₀ (RowSum.angle G) w +
      X₁*Cut.weighted (rowMeasure d) σ₁ (RowSum.angle G) w := by
  have hK := zero_le_one.trans h.one
  unfold refPhase Cut.weighted
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((h.weighted_at h.ref₀ hK w).const_mul _) ((h.weighted_at h.ref₁ hK w).const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

omit [IsFiniteMeasure μ] in
include h in
lemma near_eq (w : Ω) :
    (Cut.weighted (rowMeasure d) (fun z => θ₀ z - σ₀ z) (RowSum.angle G) w =
      Cut.weighted (rowMeasure d) θ₀ (RowSum.angle G) w -
        Cut.weighted (rowMeasure d) σ₀ (RowSum.angle G) w) ∧
    Cut.weighted (rowMeasure d) (fun z => θ₁ z - σ₁ z) (RowSum.angle G) w =
      Cut.weighted (rowMeasure d) θ₁ (RowSum.angle G) w -
        Cut.weighted (rowMeasure d) σ₁ (RowSum.angle G) w := by
  have hK := zero_le_one.trans h.one
  have hM : 0 < M := by linarith [h.scale]
  have hKM : 0 ≤ K/M := by positivity
  have aux {j : ℕ} {σ θ : RowIndex d × ℝ → ℝ} (h₁ : BandBound M K j σ)
      (h₂ : BandBound M (K/M) j (fun z => θ z - σ z)) :
      Cut.weighted (rowMeasure d) (fun z => θ z - σ z) (RowSum.angle G) w =
        Cut.weighted (rowMeasure d) θ (RowSum.angle G) w -
          Cut.weighted (rowMeasure d) σ (RowSum.angle G) w := by
    have hi : Integrable (fun z => θ z * RowSum.angle G w z) (rowMeasure d) := by
      refine ((h.weighted_at h₂ hKM w).add (h.weighted_at h₁ hK w)).congr
        (ae_of_all _ fun z => ?_)
      simp only [Pi.add_apply]
      ring
    unfold Cut.weighted
    rw [← integral_sub hi (h.weighted_at h₁ hK w)]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  exact ⟨aux h.ref₀ h.near₀,aux h.ref₁ h.near₁⟩

omit [IsFiniteMeasure μ] in
include h in
lemma band_measurable {A : ℝ} {j : ℕ} {f : RowIndex d × ℝ → ℝ} (hf : BandBound M A j f) :
    Measurable (Cut.weighted (rowMeasure d) f (RowSum.angle G)) :=
  Cut.measurable_weighted _ hf.measurable (RowSum.phase_measurable h.ball.measurable)

omit [IsFiniteMeasure μ] in
include h in
lemma refLoss_measurable : Measurable (refLoss G σ₀ σ₁ X₀ X₁) :=
  Cut.measurable_weighted _ ((h.ref₀.measurable.const_mul _).add
    (h.ref₁.measurable.const_mul _)).abs (RowSum.lossAt_measurable h.ball.measurable)

omit [IsFiniteMeasure μ] in
include h in
lemma refLoss_nonneg (w : Ω) : 0 ≤ refLoss G σ₀ σ₁ X₀ X₁ w :=
  integral_nonneg fun z => mul_nonneg (abs_nonneg _) (RowSum.lossAt_bounds h.ball.unit w z).1

/-- The constant in the bound of a band approximation in mean square. -/
def bandConstant (d : ℕ) : ℝ := 27*(d+1)*π

lemma bandConstant_pos : 0 < bandConstant d := by unfold bandConstant; positivity

include h in
/-- The mean loss on a ball. -/
lemma loss_ball {r : ℝ} (hr : 0 < r) (hr' : r ≤ r₀) :
    IntegrableOn (refLoss G σ₀ σ₁ X₀ X₁) {w | n w ≤ r} μ ∧
    (∫ w in {w | n w ≤ r}, refLoss G σ₀ σ₁ X₀ X₁ w ∂μ) ≤
      122*d*π*K^2*(|X₀| * M^2+|X₁| * M)*(r^3*scaleLog r^10) := by
  have hK : 0 < K := zero_lt_one.trans_le h.one
  have hM : 0 < M := by linarith [h.scale]
  have h₁ : r ≤ 1/2 := by linarith [h.small]
  obtain ⟨hi₀,hb₀⟩ := h.ball.loss h.ref₀ h.scale hK hr h₁
  obtain ⟨hi₁,hb₁⟩ := h.ball.loss h.ref₁ h.scale hK hr h₁
  have hl {A : ℝ} {j : ℕ} {f : RowIndex d × ℝ → ℝ} (hf : BandBound M A j f) (hA : 0 ≤ A) (w : Ω) :
      Integrable (fun z => |f z| * RowSum.lossAt G w z) (rowMeasure d) :=
    integrable_weighted_at (g := RowSum.lossAt G) (A := 2) (hf.mass h.scale hA).1.abs
      (fun _ => (RowSum.lossAt_measurable h.ball.measurable).comp measurable_prodMk_left)
      (fun w z => by
        rw [abs_of_nonneg (RowSum.lossAt_bounds h.ball.unit w z).1]
        exact (RowSum.lossAt_bounds h.ball.unit w z).2) w
  have hle (w : Ω) : refLoss G σ₀ σ₁ X₀ X₁ w ≤
      |X₀| * Cut.weighted (rowMeasure d) (fun x => |σ₀ x|) (RowSum.lossAt G) w +
        |X₁| * Cut.weighted (rowMeasure d) (fun x => |σ₁ x|) (RowSum.lossAt G) w := by
    unfold refLoss Cut.weighted
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      ((hl h.ref₀ hK.le w).const_mul _) ((hl h.ref₁ hK.le w).const_mul _)]
    refine integral_mono_of_nonneg (ae_of_all _ fun z =>
      mul_nonneg (abs_nonneg _) (RowSum.lossAt_bounds h.ball.unit w z).1)
      (((hl h.ref₀ hK.le w).const_mul _).add ((hl h.ref₁ hK.le w).const_mul _))
      (ae_of_all _ fun z => ?_)
    have h₂ := (abs_add_le (X₀*σ₀ z) (X₁*σ₁ z))
    rw [abs_mul,abs_mul] at h₂
    have h₃ := mul_le_mul_of_nonneg_right h₂ (RowSum.lossAt_bounds h.ball.unit w z).1
    dsimp only
    linarith
  have hdom := (hi₀.const_mul |X₀|).add (hi₁.const_mul |X₁|)
  refine ⟨hdom.mono' h.refLoss_measurable.aestronglyMeasurable (ae_of_all _ fun w => ?_),?_⟩
  · rw [Real.norm_of_nonneg (h.refLoss_nonneg w)]
    exact hle w
  · refine (integral_mono_of_nonneg (ae_of_all _ fun w => h.refLoss_nonneg w) hdom
      (ae_of_all _ hle)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hi₀.const_mul _) (hi₁.const_mul _),integral_const_mul,integral_const_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left hb₀ (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hb₁ (abs_nonneg _))).trans (le_of_eq ?_)
    field_simp

include h in
/-- The mean difference of the cosines of the two band approximations on a ball. -/
lemma mismatch_ball {r : ℝ} (hr : 0 < r) (hr' : r ≤ r₀) :
    (∫ w in {w | n w ≤ r}, |cos (refPhase G σ₀ σ₁ X₀ X₁ w) -
      cos (X₀*Cut.weighted (rowMeasure d) θ₀ (RowSum.angle G) w +
        X₁*Cut.weighted (rowMeasure d) θ₁ (RowSum.angle G) w)| ∂μ) ≤
      6*bandConstant d^2*K^3*((1+|X₀|+|X₁|/M)^2/M)*(r^3*scaleLog r^10) := by
  have hK : 0 < K := zero_lt_one.trans_le h.one
  have hM : 0 < M := by linarith [h.scale]
  have hM₁ : 1 ≤ M := by linarith [h.scale]
  have h₁ : r ≤ 1/2 := by linarith [h.small]
  have hc := bandConstant_pos (d := d)
  obtain ⟨c,hcd⟩ : ∃ c, c = bandConstant d := ⟨_,rfl⟩
  rw [← hcd] at hc ⊢
  obtain ⟨T,hT⟩ : ∃ T, T = K*r^3*scaleLog r^10 := ⟨_,rfl⟩
  have hT₀ : 0 ≤ T := hT ▸ h.ball.cube_nonneg hr h₁
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = 1+|X₀|+|X₁|/M := ⟨_,rfl⟩
  have hZ₁ : 1 ≤ Z := by rw [hZ]; linarith [abs_nonneg X₀,div_nonneg (abs_nonneg X₁) hM.le]
  have hZ₂ : X₀^2 + (X₁/M)^2 ≤ Z^2 := by
    have h₂ : (X₁/M)^2 = (|X₁|/M)^2 := by rw [div_pow,div_pow,sq_abs]
    rw [h₂,← sq_abs X₀,hZ]
    nlinarith [abs_nonneg X₀,div_nonneg (abs_nonneg X₁) hM.le,
      mul_nonneg (abs_nonneg X₀) (div_nonneg (abs_nonneg X₁) hM.le)]
  have hKM : 0 < K/M := by positivity
  have hsec {A : ℝ} {j : ℕ} {f : RowIndex d × ℝ → ℝ} (hf : BandBound M A j f) (hA : 0 < A) :=
    h.ball.second hf h.scale hA hr h₁
  have hcomb {A : ℝ} (hA : 0 < A) {f g : RowIndex d × ℝ → ℝ} (hf : BandBound M A 0 f)
      (hg : BandBound M A 1 g) :
      IntegrableOn (fun w => (X₀*Cut.weighted (rowMeasure d) f (RowSum.angle G) w +
        X₁*Cut.weighted (rowMeasure d) g (RowSum.angle G) w)^2) {w | n w ≤ r} μ ∧
      (∫ w in {w | n w ≤ r}, (X₀*Cut.weighted (rowMeasure d) f (RowSum.angle G) w +
        X₁*Cut.weighted (rowMeasure d) g (RowSum.angle G) w)^2 ∂μ) ≤ 2*(c*A*Z)^2*T := by
    obtain ⟨hi₀,hb₀⟩ := hsec hf hA
    obtain ⟨hi₁,hb₁⟩ := hsec hg hA
    have hdom := (hi₀.const_mul (2*X₀^2)).add (hi₁.const_mul (2*X₁^2))
    have hle (w : Ω) : (X₀*Cut.weighted (rowMeasure d) f (RowSum.angle G) w +
        X₁*Cut.weighted (rowMeasure d) g (RowSum.angle G) w)^2 ≤
        2*X₀^2*Cut.weighted (rowMeasure d) f (RowSum.angle G) w^2 +
          2*X₁^2*Cut.weighted (rowMeasure d) g (RowSum.angle G) w^2 := by
      nlinarith [sq_nonneg (X₀*Cut.weighted (rowMeasure d) f (RowSum.angle G) w -
        X₁*Cut.weighted (rowMeasure d) g (RowSum.angle G) w)]
    refine ⟨hdom.mono' ((((h.band_measurable hf).const_mul _).add
      ((h.band_measurable hg).const_mul _)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun w => ?_),?_⟩
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle w
    · refine (integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) hdom
        (ae_of_all _ hle)).trans ?_
      simp only [Pi.add_apply]
      rw [integral_add (hi₀.const_mul _) (hi₁.const_mul _),integral_const_mul,integral_const_mul]
      rw [← hT] at hb₀ hb₁
      refine (add_le_add (mul_le_mul_of_nonneg_left hb₀ (by positivity))
        (mul_le_mul_of_nonneg_left hb₁ (by positivity))).trans ?_
      have h₂ : 2*X₀^2*((27*(d+1)*π*A/M^0)^2*T) + 2*X₁^2*((27*(d+1)*π*A/M^1)^2*T) =
          2*(c*A)^2*T*(X₀^2+(X₁/M)^2) := by
        rw [hcd]; unfold bandConstant; field_simp
      rw [h₂]
      calc _ ≤ 2*(c*A)^2*T*Z^2 := mul_le_mul_of_nonneg_left hZ₂ (by positivity)
        _ = _ := by ring
  obtain ⟨hd₁,hd₂⟩ := hcomb hKM h.near₀ h.near₁
  obtain ⟨he₁,he₂⟩ := hcomb hK h.ref₀ h.ref₁
  obtain ⟨p,hp⟩ : ∃ p : Ω → ℝ, p = refPhase G σ₀ σ₁ X₀ X₁ := ⟨_,rfl⟩
  obtain ⟨q,hq⟩ : ∃ q : Ω → ℝ, q = fun w =>
      X₀*Cut.weighted (rowMeasure d) θ₀ (RowSum.angle G) w +
        X₁*Cut.weighted (rowMeasure d) θ₁ (RowSum.angle G) w := ⟨_,rfl⟩
  have hpq (w) : X₀*Cut.weighted (rowMeasure d) (fun z => θ₀ z - σ₀ z) (RowSum.angle G) w +
      X₁*Cut.weighted (rowMeasure d) (fun z => θ₁ z - σ₁ z) (RowSum.angle G) w = q w - p w := by
    rw [(h.near_eq w).1,(h.near_eq w).2,hp,hq,h.refPhase_eq]; ring
  have hpe (w) : X₀*Cut.weighted (rowMeasure d) σ₀ (RowSum.angle G) w +
      X₁*Cut.weighted (rowMeasure d) σ₁ (RowSum.angle G) w = p w := by
    rw [hp,h.refPhase_eq]
  simp only [hpq] at hd₁ hd₂
  simp only [hpe] at he₁ he₂
  change (∫ w in {w | n w ≤ r}, |cos (refPhase G σ₀ σ₁ X₀ X₁ w) - cos ((fun w =>
      X₀*Cut.weighted (rowMeasure d) θ₀ (RowSum.angle G) w +
        X₁*Cut.weighted (rowMeasure d) θ₁ (RowSum.angle G) w) w)| ∂μ) ≤ _
  rw [← hp,← hq]
  have hsq (w) : (p w - q w)^2 = (q w - p w)^2 := by ring
  have hpm : Measurable p := by
    have : p = fun w => X₀*Cut.weighted (rowMeasure d) σ₀ (RowSum.angle G) w +
        X₁*Cut.weighted (rowMeasure d) σ₁ (RowSum.angle G) w := funext fun w => (hpe w).symm
    rw [this]
    exact ((h.band_measurable h.ref₀).const_mul _).add ((h.band_measurable h.ref₁).const_mul _)
  have hqm : Measurable q := by
    have : q = fun w => p w + (X₀*Cut.weighted (rowMeasure d) (fun z => θ₀ z - σ₀ z)
        (RowSum.angle G) w + X₁*Cut.weighted (rowMeasure d) (fun z => θ₁ z - σ₁ z)
          (RowSum.angle G) w) := funext fun w => by rw [hpq]; ring
    rw [this]
    exact hpm.add (((h.band_measurable h.near₀).const_mul _).add
      ((h.band_measurable h.near₁).const_mul _))
  have hsum := (he₁.const_mul 8).add (hd₁.const_mul 2)
  have hsle (w) : (p w + q w)^2 ≤ 8*p w^2 + 2*(q w - p w)^2 := by
    nlinarith [sq_nonneg (2*p w - (q w - p w))]
  have hmean := cos_mean (μ := μ) (p := p) (q := q) (s := {w | n w ≤ r}) (a := 2*(c*(K/M)*Z))
    (b := 5*(c*K*Z)) (T := T) (by positivity) (by positivity)
    (by simp only [hsq]; exact hd₁)
    (by
      simp only [hsq]
      refine hd₂.trans ?_
      have : 0 ≤ (c*(K/M)*Z)^2*T := by positivity
      nlinarith)
    (hsum.mono' ((hpm.add hqm).pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsle w))
    (by
      refine (integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) hsum
        (ae_of_all _ hsle)).trans ?_
      simp only [Pi.add_apply]
      rw [integral_add (he₁.const_mul _) (hd₁.const_mul _),integral_const_mul,integral_const_mul]
      have h₂ : (c*(K/M)*Z)^2 ≤ (c*K*Z)^2 := by
        have : K/M ≤ K := div_le_self hK.le hM₁
        gcongr
      have h₃ := mul_le_mul_of_nonneg_right h₂ hT₀
      have h₄ : 0 ≤ (c*K*Z)^2*T := by positivity
      nlinarith)
  refine hmean.trans ?_
  have h₂ : 2*(c*(K/M)*Z)*(5*(c*K*Z))*T/2 = 5*(c^2*K^3*(Z^2/M)*(r^3*scaleLog r^10)) := by
    rw [hT]; ring
  have h₃ : 6*c^2*K^3*(Z^2/M)*(r^3*scaleLog r^10) =
      6*(c^2*K^3*(Z^2/M)*(r^3*scaleLog r^10)) := by ring
  rw [← hZ,h₂,h₃]
  have h₄ := scaleLog_one hr (by linarith : r ≤ 1)
  have h₅ : 0 ≤ c^2*K^3*(Z^2/M)*(r^3*scaleLog r^10) := by positivity
  linarith

/-- The phase formed from the momentum and the frequency. -/
def physicalPhase (k ω : Ω → ℝ) (X₀ X₁ : ℝ) (w : Ω) : ℝ := X₁*ω w - X₀*k w

/-- The constant of the comparison. -/
def compareConstant (d : ℕ) (K : ℝ) : ℝ := 122*d*π*K^2 + 6*bandConstant d^2*K^3 + K

include h in
/-- The mean error on a ball. -/
lemma error_ball {r : ℝ} (hr : 0 < r) (hr' : r ≤ r₀) :
    IntegrableOn (fun w => refLoss G σ₀ σ₁ X₀ X₁ w +
      |cos (refPhase G σ₀ σ₁ X₀ X₁ w) - cos (physicalPhase k ω X₀ X₁ w)|) {w | n w ≤ r} μ ∧
    (∫ w in {w | n w ≤ r}, (refLoss G σ₀ σ₁ X₀ X₁ w +
      |cos (refPhase G σ₀ σ₁ X₀ X₁ w) - cos (physicalPhase k ω X₀ X₁ w)|) ∂μ) ≤
      compareConstant d K*errorSize M X₀ X₁*r^3*scaleLog r^14 := by
  have hK : 0 < K := zero_lt_one.trans_le h.one
  have hM : 0 < M := by linarith [h.scale]
  have hKM : 0 < K/M := by positivity
  obtain ⟨hl₁,hl₂⟩ := h.loss_ball (X₀ := X₀) (X₁ := X₁) hr hr'
  have hm := h.mismatch_ball (X₀ := X₀) (X₁ := X₁) hr hr'
  obtain ⟨hs₁,hs₂⟩ := h.static r hr hr'
  obtain ⟨ht₁,ht₂⟩ := h.time r hr hr'
  have hθ₀ : Measurable (Cut.weighted (rowMeasure d) θ₀ (RowSum.angle G)) := by
    have : Cut.weighted (rowMeasure d) θ₀ (RowSum.angle G) = fun w =>
        Cut.weighted (rowMeasure d) (fun z => θ₀ z - σ₀ z) (RowSum.angle G) w +
          Cut.weighted (rowMeasure d) σ₀ (RowSum.angle G) w := funext fun w => by
      rw [(h.near_eq w).1]; ring
    rw [this]; exact (h.band_measurable h.near₀).add (h.band_measurable h.ref₀)
  have hθ₁ : Measurable (Cut.weighted (rowMeasure d) θ₁ (RowSum.angle G)) := by
    have : Cut.weighted (rowMeasure d) θ₁ (RowSum.angle G) = fun w =>
        Cut.weighted (rowMeasure d) (fun z => θ₁ z - σ₁ z) (RowSum.angle G) w +
          Cut.weighted (rowMeasure d) σ₁ (RowSum.angle G) w := funext fun w => by
      rw [(h.near_eq w).2]; ring
    rw [this]; exact (h.band_measurable h.near₁).add (h.band_measurable h.ref₁)
  obtain ⟨β₀,hβ₀⟩ : ∃ β, β = Cut.weighted (rowMeasure d) θ₀ (RowSum.angle G) := ⟨_,rfl⟩
  obtain ⟨β₁,hβ₁⟩ : ∃ β, β = Cut.weighted (rowMeasure d) θ₁ (RowSum.angle G) := ⟨_,rfl⟩
  rw [← hβ₀] at hm hs₁ hs₂ hθ₀
  rw [← hβ₁] at hm ht₁ ht₂ hθ₁
  have hpm : Measurable (refPhase G σ₀ σ₁ X₀ X₁) :=
    Cut.measurable_weighted _ ((h.ref₀.measurable.const_mul _).add
      (h.ref₁.measurable.const_mul _)) (RowSum.phase_measurable h.ball.measurable)
  have hcos : IntegrableOn (fun w => |cos (refPhase G σ₀ σ₁ X₀ X₁ w) - cos (X₀*β₀ w + X₁*β₁ w)|)
      {w | n w ≤ r} μ := by
    refine (integrable_const (2:ℝ)).mono' ((hpm.cos).sub
      ((hθ₀.const_mul _).add (hθ₁.const_mul _)).cos).abs.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs,abs_abs,abs_le]
    constructor <;> linarith [Real.neg_one_le_cos (refPhase G σ₀ σ₁ X₀ X₁ w),
      Real.cos_le_one (refPhase G σ₀ σ₁ X₀ X₁ w),Real.neg_one_le_cos (X₀*β₀ w + X₁*β₁ w),
      Real.cos_le_one (X₀*β₀ w + X₁*β₁ w)]
  have hdom := (hl₁.add hcos).add ((hs₁.const_mul |X₀|).add (ht₁.const_mul |X₁|))
  have hle (w) : refLoss G σ₀ σ₁ X₀ X₁ w +
      |cos (refPhase G σ₀ σ₁ X₀ X₁ w) - cos (physicalPhase k ω X₀ X₁ w)| ≤
      refLoss G σ₀ σ₁ X₀ X₁ w + |cos (refPhase G σ₀ σ₁ X₀ X₁ w) - cos (X₀*β₀ w + X₁*β₁ w)| +
        (|X₀| * |k w + β₀ w| + |X₁| * |ω w - β₁ w|) := by
    have h₁ := abs_sub_le (cos (refPhase G σ₀ σ₁ X₀ X₁ w)) (cos (X₀*β₀ w + X₁*β₁ w))
      (cos (physicalPhase k ω X₀ X₁ w))
    have h₂ : |cos (X₀*β₀ w + X₁*β₁ w) - cos (physicalPhase k ω X₀ X₁ w)| ≤
        |X₀| * |k w + β₀ w| + |X₁| * |ω w - β₁ w| := by
      refine (Real.abs_cos_sub_cos_le _ _).trans ?_
      have h₃ : X₀*β₀ w + X₁*β₁ w - physicalPhase k ω X₀ X₁ w =
          X₀*(k w + β₀ w) - X₁*(ω w - β₁ w) := by unfold physicalPhase; ring
      rw [h₃,← abs_mul,← abs_mul]
      exact abs_sub _ _
    linarith
  have hfm : Measurable fun w => refLoss G σ₀ σ₁ X₀ X₁ w +
      |cos (refPhase G σ₀ σ₁ X₀ X₁ w) - cos (physicalPhase k ω X₀ X₁ w)| :=
    h.refLoss_measurable.add ((hpm.cos).sub (((h.frequency.const_mul _).sub
      (h.momentum.const_mul _)).cos)).abs
  have h₀ (w) : 0 ≤ refLoss G σ₀ σ₁ X₀ X₁ w +
      |cos (refPhase G σ₀ σ₁ X₀ X₁ w) - cos (physicalPhase k ω X₀ X₁ w)| :=
    add_nonneg (h.refLoss_nonneg w) (abs_nonneg _)
  refine ⟨hdom.mono' hfm.aestronglyMeasurable (ae_of_all _ fun w => ?_),?_⟩
  · rw [Real.norm_of_nonneg (h₀ w)]; exact hle w
  refine (integral_mono_of_nonneg (ae_of_all _ h₀) hdom (ae_of_all _ hle)).trans ?_
  rw [integral_add' (hl₁.add hcos) ((hs₁.const_mul _).add (ht₁.const_mul _)),
    integral_add' hl₁ hcos,integral_add' (hs₁.const_mul _) (ht₁.const_mul _),integral_const_mul,
    integral_const_mul]
  have hL := scaleLog_one hr (by linarith [h.small] : r ≤ 1)
  have hL' : scaleLog r^10 ≤ scaleLog r^14 := pow_le_pow_right₀ hL (by norm_num)
  obtain ⟨a,ha⟩ : ∃ a, a = |X₀| * M^2 + |X₁| * M := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, b = (1+|X₀|+|X₁|/M)^2/M := ⟨_,rfl⟩
  have ha₀ : 0 ≤ a := by rw [ha]; positivity
  have hb₀ : 0 ≤ b := by rw [hb]; positivity
  obtain ⟨t,ht⟩ : ∃ t, t = r^3*scaleLog r^14 := ⟨_,rfl⟩
  have ht₀ : 0 ≤ t := by rw [ht]; positivity
  have htt : r^3*scaleLog r^10 ≤ t := by rw [ht]; gcongr
  have hsz : errorSize M X₀ X₁ = a + b := by rw [ha,hb]; rfl
  rw [← ha] at hl₂
  rw [← hb] at hm
  have hc := bandConstant_pos (d := d)
  have e₁ := hl₂.trans (mul_le_mul_of_nonneg_left htt (by positivity))
  have e₂ := hm.trans (mul_le_mul_of_nonneg_left htt (by positivity))
  have e₃ := mul_le_mul_of_nonneg_left hs₂ (abs_nonneg X₀)
  have e₄ := mul_le_mul_of_nonneg_left ht₂ (abs_nonneg X₁)
  have e₅ : |X₀| * (K*M^2*r^3*scaleLog r^14) + |X₁| * (K*M*r^3*scaleLog r^14) = K*(a*t) := by
    rw [ha,ht]; ring
  have e₆ : compareConstant d K*errorSize M X₀ X₁*r^3*scaleLog r^14 =
      122*d*π*K^2*a*t + 6*bandConstant d^2*K^3*b*t + K*(a*t) +
        (122*d*π*K^2*b*t + 6*bandConstant d^2*K^3*a*t + K*(b*t)) := by
    rw [hsz,ht]; unfold compareConstant; ring
  have e₇ : 0 ≤ 122*d*π*K^2*b*t + 6*bandConstant d^2*K^3*a*t + K*(b*t) := by positivity
  rw [e₆]
  linarith

include h in
/-- **The comparison of the two cosines.** -/
theorem compare
    (hi : Integrable (fun w => (1 - exp (-refLoss G σ₀ σ₁ X₀ X₁ w) *
      cos (refPhase G σ₀ σ₁ X₀ X₁ w))/δ w^2) μ) :
    Integrable (fun w => (1 - cos (physicalPhase k ω X₀ X₁ w))/δ w^2) μ ∧
    |(∫ w, (1 - cos (physicalPhase k ω X₀ X₁ w))/δ w^2 ∂μ) -
      ∫ w, (1 - exp (-refLoss G σ₀ σ₁ X₀ X₁ w) * cos (refPhase G σ₀ σ₁ X₀ X₁ w))/δ w^2 ∂μ| ≤
      π^2*(shellSum 14*compareConstant d K + 2*K)*
        (errorSize M X₀ X₁*r₀*scaleLog r₀^14 + 1/r₀) := by
  have hK : 0 < K := zero_lt_one.trans_le h.one
  have hM : 0 < M := by linarith [h.scale]
  have hc := bandConstant_pos (d := d)
  have hr := h.radius
  have hcc : 0 < compareConstant d K := by unfold compareConstant; positivity
  have hsz := errorSize_nonneg (X₀ := X₀) (X₁ := X₁) hM
  obtain ⟨L,hL⟩ : ∃ L, L = refLoss G σ₀ σ₁ X₀ X₁ := ⟨_,rfl⟩
  obtain ⟨p,hp⟩ : ∃ p, p = refPhase G σ₀ σ₁ X₀ X₁ := ⟨_,rfl⟩
  obtain ⟨q,hq⟩ : ∃ q, q = physicalPhase k ω X₀ X₁ := ⟨_,rfl⟩
  have hpm : Measurable p := by
    rw [hp]
    exact Cut.measurable_weighted _ ((h.ref₀.measurable.const_mul _).add
      (h.ref₁.measurable.const_mul _)) (RowSum.phase_measurable h.ball.measurable)
  have hqm : Measurable q := by
    rw [hq]; exact (h.frequency.const_mul _).sub (h.momentum.const_mul _)
  have hLm : Measurable L := by rw [hL]; exact h.refLoss_measurable
  have hL₀ (w) : 0 ≤ L w := by rw [hL]; exact h.refLoss_nonneg w
  obtain ⟨f,hf⟩ : ∃ f : Ω → ℝ, f = fun w => L w + |cos (p w) - cos (q w)| := ⟨_,rfl⟩
  have hfm : Measurable f := by rw [hf]; exact hLm.add ((hpm.cos).sub hqm.cos).abs
  have hf₀ (w) : 0 ≤ f w := by rw [hf]; exact add_nonneg (hL₀ w) (abs_nonneg _)
  obtain ⟨hin₁,hin₂⟩ := inner_integral (q := 14) (A := compareConstant d K*errorSize M X₀ X₁)
    h.ball.radius hfm hf₀ h.pos hr (by linarith [h.small]) (by positivity) (fun r hr hr' => by
      rw [hf,hL,hp,hq]; exact h.error_ball hr hr')
  obtain ⟨hout₁,hout₂⟩ := outer_integral h.ball.radius hr hK.le h.mass
  rw [← hL,← hp] at hi ⊢
  rw [← hq]
  obtain ⟨D,hD⟩ : ∃ D : Ω → ℝ, D = fun w => (exp (-L w)*cos (p w) - cos (q w))/δ w^2 := ⟨_,rfl⟩
  have hDm : Measurable D := by
    rw [hD]
    exact ((hLm.neg.exp.mul hpm.cos).sub hqm.cos).div (h.factor.pow_const 2)
  have hexp (w) : 0 < exp (-L w) ∧ exp (-L w) ≤ 1 ∧ 1 - L w ≤ exp (-L w) :=
    ⟨exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hL₀ w)),by
      linarith [Real.add_one_le_exp (-L w)]⟩
  have hnum₁ (w) : |exp (-L w)*cos (p w) - cos (q w)| ≤ f w := by
    have h₁ : exp (-L w)*cos (p w) - cos (q w) =
        -((1 - exp (-L w))*cos (p w)) + (cos (p w) - cos (q w)) := by ring
    rw [h₁,hf]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    obtain ⟨h₂,h₃,h₄⟩ := hexp w
    rw [abs_neg,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1 - exp (-L w))]
    exact (mul_le_of_le_one_right (by linarith) (Real.abs_cos_le_one _)).trans (by linarith)
  have hnum₂ (w) : |exp (-L w)*cos (p w) - cos (q w)| ≤ 2 := by
    obtain ⟨h₂,h₃,h₄⟩ := hexp w
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos h₂]
    have := mul_le_one₀ h₃ (abs_nonneg _) (Real.abs_cos_le_one (p w))
    linarith [Real.abs_cos_le_one (q w)]
  have hfac : ∀ᵐ w ∂μ, 1/δ w^2 ≤ π^2/4*(1/n w^2) := by
    filter_upwards [h.pos] with w hw
    have h₁ := h.chord w
    have h₂ : 0 < 2/π*n w := by positivity
    calc 1/δ w^2 ≤ 1/(2/π*n w)^2 := one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ h₂.le h₁ 2)
      _ = _ := by field_simp; ring
  have hD₁ : ∀ᵐ w ∂μ, |D w| ≤ π^2/4*(f w/n w^2) := by
    filter_upwards [hfac] with w hw
    rw [hD]
    dsimp only
    rw [abs_div,abs_of_nonneg (sq_nonneg (δ w)),div_eq_mul_one_div]
    calc _ ≤ f w*(π^2/4*(1/n w^2)) := mul_le_mul (hnum₁ w) hw (by positivity) (hf₀ w)
      _ = _ := by ring
  have hD₂ : ∀ᵐ w ∂μ, |D w| ≤ π^2/2*(1/n w^2) := by
    filter_upwards [hfac] with w hw
    rw [hD]
    dsimp only
    rw [abs_div,abs_of_nonneg (sq_nonneg (δ w)),div_eq_mul_one_div]
    calc _ ≤ 2*(π^2/4*(1/n w^2)) := mul_le_mul (hnum₂ w) hw (by positivity) (by norm_num)
      _ = _ := by ring
  have hi₁ : IntegrableOn D {w | n w ≤ r₀} μ :=
    (hin₁.const_mul (π^2/4)).mono' hDm.aestronglyMeasurable (ae_restrict_of_ae hD₁)
  have hi₂ : IntegrableOn D {w | r₀ < n w} μ :=
    (hout₁.const_mul (π^2/2)).mono' hDm.aestronglyMeasurable (ae_restrict_of_ae hD₂)
  have hcompl : {w | r₀ < n w} = {w | n w ≤ r₀}ᶜ := by ext w; simp
  have hset : MeasurableSet {w | n w ≤ r₀} := measurableSet_le h.ball.radius measurable_const
  have hiD : Integrable D μ := by
    rw [hcompl] at hi₂
    exact integrableOn_univ.mp (Set.union_compl_self {w | n w ≤ r₀} ▸ hi₁.union hi₂)
  have heq (w) : (1 - cos (q w))/δ w^2 =
      (1 - exp (-L w)*cos (p w))/δ w^2 + D w := by rw [hD]; ring
  have hq' : Integrable (fun w => (1 - cos (q w))/δ w^2) μ :=
    (hi.add hiD).congr (ae_of_all _ fun w => (heq w).symm)
  refine ⟨hq',?_⟩
  have h₁ : (∫ w, (1 - cos (q w))/δ w^2 ∂μ) -
      ∫ w, (1 - exp (-L w)*cos (p w))/δ w^2 ∂μ = ∫ w, D w ∂μ := by
    simp only [heq]
    rw [integral_add hi hiD]
    ring
  rw [h₁,← integral_add_compl hset hiD,← hcompl]
  have h₂ : |∫ w in {w | n w ≤ r₀}, D w ∂μ| ≤
      π^2/4*(4*shellSum 14*(compareConstant d K*errorSize M X₀ X₁*r₀*scaleLog r₀^14)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hin₁.const_mul (π^2/4)) (ae_restrict_of_ae hD₁)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hin₂ (by positivity)
  have h₃ : |∫ w in {w | r₀ < n w}, D w ∂μ| ≤ π^2/2*(4*K/r₀) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hout₁.const_mul (π^2/2)) (ae_restrict_of_ae hD₂)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hout₂ (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add h₂ h₃).trans ?_)
  have hlog := scaleLog_one hr (by linarith [h.small] : r₀ ≤ 1)
  have hS := shellSum_nonneg 14
  have e : π^2*(shellSum 14*compareConstant d K + 2*K)*
      (errorSize M X₀ X₁*r₀*scaleLog r₀^14 + 1/r₀) =
      π^2/4*(4*shellSum 14*(compareConstant d K*errorSize M X₀ X₁*r₀*scaleLog r₀^14)) +
        π^2/2*(4*K/r₀) + (π^2*shellSum 14*compareConstant d K*(1/r₀) +
          2*π^2*K*(errorSize M X₀ X₁*r₀*scaleLog r₀^14)) := by ring
  rw [e]
  have : 0 ≤ π^2*shellSum 14*compareConstant d K*(1/r₀) +
      2*π^2*K*(errorSize M X₀ X₁*r₀*scaleLog r₀^14) := by positivity
  linarith

end PhaseModel

end Kpz.ThermalPressure

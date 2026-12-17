import Kpz.ThermalPressure.PhaseProbe

/-!
# Charge extraction with explicit spectral, contour and chord errors
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Ω → ℂ → ℂ} {t T B K L : ℝ} {z : ℂ}

open Angle


open ThermalState.Fusion ThermalHierarchy PhaseEnergy
open ThermalState.Fusion (realPart)
variable {d : ℕ} {P W : Family d} {J : ℂ} {site : RowIndex d} {r : ℕ} {c : Flows}

attribute [local irreducible] stripPhase

lemma LinearTest.gap {f : ℂ → ℂ} {A : ℝ}
    (hs : LinearTest (Jet.Strip.sides f t) (2*A))
    (hf : LinearTest (fun x : ℝ => (f x).re) A) :
    LinearTest (gap f t) (4*A) := by
  have hp := hf.nonneg
  refine ⟨by positivity,hs.measurable.sub (measurable_const.mul hf.measurable),fun x => ?_⟩
  unfold PhaseEnergy.gap
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact (add_le_add (hs.growth x) (mul_le_mul_of_nonneg_left (hf.growth x)
    (by norm_num : (0:ℝ)≤2))).trans_eq (by ring)

def chordLoss (T L B K : ℝ) :=
  8 * ((log L+2)*(K/2)+(2/L)*B) * (-log (1-T))

lemma PhaseEnergy.replacement (h : PhaseEnergy μ F T B)
    (ha : StripMean μ (fun w => stripPhase (F w))) (hT : 1/2 ≤ T)
    (Z : Jet.Test Ω) (hL : 1 ≤ L) {K : ℝ → ℝ}
    (hk : ∀ x t, t ∈ Ioc (0:ℝ) T → (∫ w, ‖conjugatePair (F w) t x - 1‖^2 ∂μ) ≤ K x)
    {g : ℝ → ℝ} (hg : Integrable (fun x => g x * (1+|x|)))
    (hi : Integrable (fun x => |g x| * chordLoss T L B (K x))) :
    |(∫ x, g x * paired μ Z F T x) - ∫ x, g x * gap (testedLift μ Z F) T x| ≤
      ∫ x, |g x| * chordLoss T L B (K x) := by
  obtain ⟨_,hx,hy⟩ := h.bounds ha Z hT
  have hp : LinearTest (paired μ Z F T) (μ.real univ) := by
    refine ⟨by positivity,h.paired_measurable Z,fun x => (h.paired_bound hT Z x).trans ?_⟩
    exact le_mul_of_one_le_right (by positivity) (by simp)
  rw [abs_sub_comm,←integral_sub ((hy.gap hx).integrable hg) (hp.integrable hg),←Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi (.of_forall fun x => ?_)
  rw [←mul_sub,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (h.paired_error hT Z hL x (hk x)) (abs_nonneg _)

def realLift (μ : Measure Ω) (Z : Jet.Test Ω) (F : Ω → ℂ → ℂ) (x : ℝ) :=
  (testedLift μ Z F x).re

def frequency (F : Ω → ℂ → ℂ) (c : Flows) (r : ℕ) (w : Ω) :=
  observation c r (stripPhase (F w))

/-- The coefficient of the aperture loss is uniform in the rectangle and the
test and independent of the finite measure. The thermal spectral measure may have any finite normalization. -/
theorem KernelIdentity.charge (h : KernelIdentity site P W c r) (hw : WeightLaw P W r J) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {μ : Measure Ω} [IsFiniteMeasure μ],
      ∀ ⦃T B L : ℝ⦄, 1/2 ≤ T → 1 ≤ L → ∀ ⦃F : Ω → ℂ → ℂ⦄,
      PhaseEnergy μ F T B → StripMean μ (fun w => stripPhase (F w)) →
      ∀ (Z : Jet.Test Ω) (K : ℝ → ℝ),
      (∀ x t, t ∈ Ioc (0:ℝ) T → (∫ w, ‖conjugatePair (F w) t x - 1‖^2 ∂μ) ≤ K x) →
      ∀ i, let g := realPart (normalizedWeight W r) i
           Integrable (fun x => |g x| * chordLoss T L B (K x)) →
           |(∫ x, g x * paired μ Z F T x) -
             (∫ x, regularDrift P W r i x * realLift μ Z F x) -
             (if i = site then ∫ w, Z.z w * frequency F c r w ∂μ else 0)| ≤
             D*(1-T)*momentCost μ T B + ∫ x, |g x| * chordLoss T L B (K x) := by
  obtain ⟨D,hD,hd⟩ := h.recover hw
  refine ⟨2*D,by positivity,?_⟩
  intro μ _ T B L hT hL F hf ha Z K hk i g hi
  have hs : SmoothAxis (normalizedWeight W r) := (hw.smooth.jet _).smul _
  obtain ⟨_,_,hm⟩ := hw.normalized.1.linear_moment hs (by omega)
  have hr := hf.replacement ha hT Z hL hk (hm i).1 hi
  obtain ⟨hc,hw₁,hw₂⟩ := hf.bounds ha Z hT
  have hu := hd T ⟨hT,hf.closed.le⟩ hc hw₂ hw₁ i
  have he : observation c r (testedLift μ Z F) = ∫ w, Z.z w * frequency F c r w ∂μ :=
    (ha.observed Z c r).2
  rw [he] at hu
  change |(∫ x, g x * gap (testedLift μ Z F) T x) - (∫ x, regularDrift P W r i x * realLift μ Z F x) -
    (if i = site then ∫ w, Z.z w * frequency F c r w ∂μ else 0)| ≤ _ at hu
  rw [show ∀ a b c : ℝ, a-b-c = ((∫ x, g x * gap (testedLift μ Z F) T x)-b-c)+
      (a-(∫ x, g x * gap (testedLift μ Z F) T x)) by intros;ring]
  exact (abs_add_le _ _).trans (add_le_add (hu.trans_eq (by ring)) hr)

end Kpz.ThermalPressure

import Kpz.Profile.ScatterGaugeConstruct
import Kpz.Profile.ScatterGaugeExchange
import Kpz.Profile.ScatterGaugeTravel

/-!
# Two finite observations of a scattering word

An observation specifies a reference cut and two real tests. Its
support can be a short segment inside an arbitrarily long word.
The law of a word after a change of origin is still a product law.
Thus ordinary, fixed-parameter scattering computes the correlation
and the relative variance at each parameter.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace Kpz.Profile.Gauge
open Scatter

variable {d ι κ β : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype β]
  {a : ι → RowLabel} {R K : ℝ} {L M : List ι}
  {ν : ι → Measure (Plane d)} [∀ i, IsProbabilityMeasure (ν i)]
  {T V : (ι → Plane d) → ι → Plane d}

structure Observation (κ : Type) [Fintype κ] (a : ι → RowLabel) (R K : ℝ) (L : List ι) where
  g : κ → ι
  w : ι → ℝ
  ε : ℝ
  cut : CutWeights L g w
  size : Small a g R K ε
  cosine : κ → ℝ
  sine : κ → ℝ
  re_le : ∀ i, |cosine i| ≤ K
  im_le : ∀ i, |sine i| ≤ K

variable (A : Observation κ a R K L) (B : Observation β a R K M)

def rotationError (ν : ι → Measure (Plane d)) [∀ i, IsProbabilityMeasure (ν i)]
    (T : (ι → Plane d) → ι → Plane d) (s : ℝ) :=
  ∫ p, ‖R • (mix B.w (spinsAt a ν M s (T p)) - mix A.w (spinsAt a ν L s p))‖^2 ∂Measure.pi ν

def testValue (A : Observation κ a R K L) (u : κ → ℝ) (X : ι → Matrix d d ℂ) :=
  ∑ i, u i • R⁻¹ • X (A.g i)

def correlation (ν : ι → Measure (Plane d)) [∀ i, IsProbabilityMeasure (ν i)]
    (T : (ι → Plane d) → ι → Plane d) (τ : Matrix d d ℂ →L[ℝ] ℝ)
    (u : κ → ℝ) (v : β → ℝ) (s : ℝ) :=
  ∫ p, τ (testValue A u (spinsAt a ν L s p) *
    testValue B v (spinsAt a ν M s (T p))) ∂Measure.pi ν

def signal (ν : ι → Measure (Plane d)) [∀ i, IsProbabilityMeasure (ν i)]
    (T : (ι → Plane d) → ι → Plane d) (τ : Matrix d d ℂ →L[ℝ] ℝ) (s : ℝ) :=
  correlation A B ν T τ A.cosine B.cosine s + correlation A B ν T τ A.sine B.sine s

theorem signal_from_slices [Nonempty κ] [Nonempty β]
    (hν : Invariant ν) (hy : MeasurePreserving T (Measure.pi ν) (Measure.pi ν))
    (hc : Continuous T) (τ : Matrix d d ℂ →L[ℝ] ℝ)
    (he : ∀ s ∈ Icc (0:ℝ) 1, rotationError A B ν T s ≤ K) :
    FromSlices τ R K (signal A B ν T τ) := by
  let X := wordSlice hν (MeasurePreserving.id (Measure.pi ν)) continuous_id A.cut A.size
  let Y := wordSlice hν hy hc B.cut B.size
  exact ⟨(ι → Plane d),κ,β,inferInstance,inferInstance,inferInstance,inferInstance,
    Measure.pi ν,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,X,Y,
    A.cosine,A.sine,B.cosine,B.sine,he,A.re_le,A.im_le,B.re_le,B.im_le,rfl⟩

def shiftedSpins (ν : ι → Measure (Plane d)) [∀ i, IsProbabilityMeasure (ν i)]
    (a : ι → RowLabel) (s : ℝ) (p : ι → Plane d) (i : ι) :=
  spin (ν i) (moved (a i) s) (p i)

lemma shiftedSpins_continuous (ν : ι → Measure (Plane d)) [∀ i, IsProbabilityMeasure (ν i)]
    (a : ι → RowLabel) (s : ℝ) : Continuous (shiftedSpins ν a s) :=
  continuous_pi fun i => (spin_continuous (ν i) _).comp (continuous_apply i)

theorem fixed_origin (hν : Invariant ν) (hl : L.Nodup) (h : Reorders a L M T) {s : ℝ}
    (hs : Separated (fun i => moved (a i) s) L)
    (hv : Reorders (fun i => moved (a i) s) L M V) (hc : Continuous V)
    {f : (ι → Matrix d d ℂ) → (ι → Matrix d d ℂ) → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ p, f (spinsAt a ν L s p) (spinsAt a ν M s (T p)) ∂Measure.pi ν) =
      ∫ p, f (shiftedSpins ν a s p) (shiftedSpins ν a s (V p)) ∂Measure.pi ν := by
  have he (p : ι → Plane d) :
      spinsAt a ν M s (T p) = shiftedSpins ν a s (V (twist a L s p)) := by
    rw [← exchange_twist hl h hs hv]
    rfl
  have h₁ := shiftedSpins_continuous ν a s
  have h₂ : Continuous fun p => f (shiftedSpins ν a s p) (shiftedSpins ν a s (V p)) :=
    hf.comp (h₁.prodMk (h₁.comp hc))
  have hm := twist_preserving hν a hl s
  have hx := integral_map (μ := Measure.pi ν) hm.measurable.aemeasurable
    h₂.aestronglyMeasurable
  rw [hm.map_eq] at hx
  simp_rw [he]
  exact hx.symm

lemma mix_continuous (w : ι → ℝ) : Continuous (mix (E := Matrix d d ℂ) w) :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).const_smul (w j)

lemma testValue_continuous (u : κ → ℝ) :
    Continuous (testValue (d := d) A u) :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_apply (A.g i)).const_smul R⁻¹).const_smul (u i)

theorem rotationError_eq (hν : Invariant ν) (h : Reorders a L M T) {s : ℝ}
    (hs : Separated (fun i => moved (a i) s) L)
    (hv : Reorders (fun i => moved (a i) s) L M V) (hc : Continuous V) :
    rotationError A B ν T s =
      ∫ p, ‖R • (mix B.w (shiftedSpins ν a s (V p)) -
        mix A.w (shiftedSpins ν a s p))‖^2 ∂Measure.pi ν := by
  apply fixed_origin hν A.cut.nodup h hs hv hc
    (f := fun x y => ‖R • (mix B.w y - mix A.w x)‖^2)
  have hu := (mix_continuous (d := d) B.w).comp
    (continuous_snd (X := ι → Matrix d d ℂ))
  exact (((hu.sub ((mix_continuous A.w).comp continuous_fst)).const_smul R).norm.pow 2)

theorem correlation_eq (hν : Invariant ν) (h : Reorders a L M T) {s : ℝ}
    (hs : Separated (fun i => moved (a i) s) L)
    (hv : Reorders (fun i => moved (a i) s) L M V) (hc : Continuous V)
    (τ : Matrix d d ℂ →L[ℝ] ℝ) (u : κ → ℝ) (v : β → ℝ) :
    correlation A B ν T τ u v s =
      ∫ p, τ (testValue A u (shiftedSpins ν a s p) *
        testValue B v (shiftedSpins ν a s (V p))) ∂Measure.pi ν := by
  apply fixed_origin hν A.cut.nodup h hs hv hc
    (f := fun x y => τ (testValue A u x * testValue B v y))
  exact τ.continuous.comp (((testValue_continuous A u).comp continuous_fst).mul
    ((testValue_continuous B v).comp continuous_snd))

end Kpz.Profile.Gauge

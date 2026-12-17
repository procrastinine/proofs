import Kpz.ModeExclusion.Resample

/-!
# What a stationary mode can contribute

We require the one-time block laws and a spatially stationary coupling
of the two times. The only additional dynamical input is that, away
from the drift, the final block can be resampled independently of the
initial one with a small probability of alteration.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


abbrev Process (Ω : Type*) := ℝ → ℝ → Ω → ℝ

def change (Z : Process Ω) (t x : ℝ) : Ω → ℝ := Z t x - Z 0 0

def statistic (μ : Measure Ω) (Y : Process Ω) : Kernel := fun t x => cumulant μ (Y t x)

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {W : Ω' → ℝ}
    {Z : Process Ω} {w : ℝ}

omit [IsProbabilityMeasure μ] in
lemma same_cumulant (h : IdentDistrib X W μ ν) : cumulant μ X = cumulant ν W := by
  have he (n : ℕ) : raw μ X n = raw ν W n :=
    (h.comp (by fun_prop : Measurable fun x : ℝ => x^n)).integral_eq
  rw [cumulant,cumulant,he,he]

structure Stationary (μ : Measure Ω) (Z : Process Ω) (r : ℝ≥0) : Prop where
  white : ∀ t, 0 ≤ t → WhiteNoise μ (Z t) r
  translate : ∀ t, 0 < t → ∀ x y, IdentDistrib (change Z t (x-y)) (Z t x - Z 0 y) μ μ

/-- The coupling used in a resampling test may be realized on a
different probability space. -/
def Resampled (μ : Measure Ω) (Z : Process Ω) (w : ℝ) (r : ℝ≥0) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ v : ℝ, δ ≤ |v-w| →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (ν : Measure Ω') (_ : IsProbabilityMeasure ν)
      (X Y X' : Ω' → ℝ) (E : Set Ω'),
      IdentDistrib (change Z t (t*v)) (X-Y) μ ν ∧
      HasLaw X (gaussianReal 0 r) ν ∧ HasLaw Y (gaussianReal 0 r) ν ∧
      HasLaw X' (gaussianReal 0 r) ν ∧ IndepFun X' Y ν ∧
      MeasurableSet E ∧ (∀ᵐ ω ∂ν, ω ∉ E → X ω = X' ω) ∧ t^4 * ν.real E ≤ C

namespace Stationary

variable (h : Stationary μ Z r) {t : ℝ} (ht : 0 < t)
include h ht

theorem centered (x : ℝ) : Centered μ (change Z t x) :=
  Normal.centered_difference ((h.white t ht.le).marginal x)
    ((h.white 0 le_rfl).marginal 0)

theorem variance (x : ℝ) : raw μ (change Z t x) 2 ≤ 4*(r:ℝ) :=
  Normal.variance_bound ((h.white t ht.le).marginal x)
    ((h.white 0 le_rfl).marginal 0)

theorem components : ∃ A B : Triple (Lp ℝ 2 μ) r (budget r),
    Components (statistic μ (change Z) t) A B :=
  ⟨_,_,(h.white t ht.le).components (h.white 0 le_rfl)
    (fun x y => same_cumulant (h.translate t ht x y))⟩

theorem cumulant_bound (x : ℝ) :
    |cumulant μ (change Z t x)| ≤ 14 * budget r + 12 * (budget r)^2 := by
  obtain ⟨A,B,e⟩ := h.components ht
  exact e.bound x

end Stationary

omit [IsProbabilityMeasure μ] in
theorem Resampled.localizes (h : Resampled μ Z w r) :
    OffDrift (statistic μ (change Z)) w := by
  intro δ hδ ε hε
  obtain ⟨C,hC⟩ := h δ hδ
  let M := 53760*(r:ℝ)^4 + C + 24*(r:ℝ)*(96*(r:ℝ)^2+C)
  filter_upwards [hC,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (M/ε)] with t hc ht hM v hv
  obtain ⟨Ω',m,ν,hν,X,Y,X',E,he,hx,hy,hx',hi,hE,ha,hb⟩ := hc v hv
  rw [statistic,same_cumulant he]
  apply le_of_mul_le_mul_left _ ht
  rw [← mul_assoc,← sq]
  refine (Normal.resample hx hy hx' hi hE ha t).trans
    (le_trans (b:=M) ?_ ((div_le_iff₀ hε).mp hM))
  unfold M
  gcongr

end Kpz.ModeExclusion

import Kpz.Profile.ScatterGaugeDerivative
import Kpz.Profile.ScatterGaugeVector

/-!
# Uniform estimates for a slice of small spins

The spins are divided by the square root R of the spatial length.
The signed difference of a suffix and an average of suffixes has
coefficients in [-1,1]. Because each real rapidity is small, the
change of spin length is absorbed in an error of order 1/R.
-/

noncomputable section
open Set MeasureTheory
namespace Kpz.Profile.Gauge

variable {ι Ω E : Type} [Fintype ι] [NormedRing E] [NormedAlgebra ℝ E]
  [MeasurableSpace E] [MeasurableSpace Ω] [TopologicalSpace Ω]

/-- Both the common rotation and the spins are in the same real
matrix algebra. The physical spin is R times the stored variable. -/
structure Slice (μ : Measure Ω) (E ι : Type) [NormedRing E] [NormedAlgebra ℝ E]
    [MeasurableSpace E] [Fintype ι] (R K : ℝ) where
  X : ℝ → Ω → ι → E
  M : ℝ → Ω → E
  speed : ℝ → ι → ℝ
  c : ι → ι → ℝ
  cont : Continuous (Function.uncurry X)
  rotation : Continuous (Function.uncurry M)
  scalar : Continuous speed
  coeff : ∀ i j, |c i j| ≤ 1
  small : ∀ s ∈ Icc (0:ℝ) 1, ∀ i, |R * speed s i| ≤ 1
  spins : ∀ s ∈ Icc (0:ℝ) 1, ∃ b : ι → ℝ, (∀ i, 0 ≤ b i) ∧ (∀ i, b i ≤ 1) ∧
    (∑ i, b i^2) ≤ K ∧
    Spins μ (fun i z => X s z i) b
  derivative : ∀ s z i, HasDerivAt (fun t => X t z i) (velocity R c (speed s) (M s z) (X s z) i) s

namespace Slice

variable {μ : Measure Ω} {R K : ℝ} (A : Slice μ E ι R K)
  {α : Type} [Fintype α] [DecidableEq α]

def field (W : Words α ι E E) (t : ℝ) (z : Ω) :=
  expansion W (A.X t z)

def error (W : Words α ι E E) (t : ℝ) (z : Ω) :=
  expansion (drift W (fun i => R * A.speed t i)) (A.X t z)

lemma field_cont (W : Words α ι E E) : Continuous (Function.uncurry (A.field W)) :=
  (expansion_continuous W).comp A.cont

lemma error_cont (W : Words α ι E E) : Continuous (Function.uncurry (A.error W)) := by
  unfold error expansion drift
  simp only [smul_apply]
  refine continuous_finsetSum _ (fun f _ => Continuous.smul ?_ ?_)
  · exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (((continuous_apply _).comp A.scalar).comp continuous_fst)
  exact (W f).cont.comp (continuous_pi fun i => (continuous_apply (f i)).comp A.cont)

theorem field_deriv (hr : 0 < R) {W : Words α ι E E} (hw : ∀ f, Covariant (W f)) (s : ℝ)
    (z : Ω) : HasDerivAt (fun t => A.field W t z)
      (turn (A.field W s z) (A.M s z) + R⁻¹ • A.error W s z +
        R • A.field (raised W A.c) s z) s := by
  have he : R⁻¹ • A.error W s z = expansion (drift W (A.speed s)) (A.X s z) := by
    rw [error,expansion,Finset.smul_sum]
    unfold expansion
    apply Finset.sum_congr rfl
    intro f _
    simp only [drift,←Finset.mul_sum,smul_apply,smul_smul,inv_mul_cancel_left₀ hr.ne']
  rw [he]
  exact expansion_deriv hw (X := fun t => A.X t z) (A.derivative s z)

variable [IsProbabilityMeasure μ] [Nonempty ι] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem field_moment {W : Words α ι E E} {B s : ℝ} (hb : 0 ≤ B) (hw : ∀ f, ‖W f‖ ≤ B)
    (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ z, ‖A.field W s z‖^4 ∂μ) ≤ momentCost E (Fintype.card α) K * B^4 := by
  obtain ⟨b,hb',hu,hK,h⟩ := A.spins s hs
  exact h.moment hb' hu hb hK hw

theorem error_moment {W : Words α ι E E} {B s : ℝ} (hb : 0 ≤ B) (hw : ∀ f, ‖W f‖ ≤ B)
    (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ z, ‖A.error W s z‖^4 ∂μ) ≤
      momentCost E (Fintype.card α) K * ((Fintype.card α:ℝ)*B)^4 := by
  obtain ⟨b,hb',hu,hK,h⟩ := A.spins s hs
  have he := drift_bound (A.small s hs) hb hw
  rw [mul_one] at he
  exact h.moment hb' hu (by positivity) hK he

end Slice
end Kpz.Profile.Gauge

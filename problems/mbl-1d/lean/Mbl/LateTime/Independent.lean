module

public import Mbl.LateTime.Weyl

/-!
# Independent phases modulo sector scalars

It suffices to exclude integer energy relations whose coefficients
sum to zero in every sector. Adding an independent uniform scalar
phase to each sector gives a distribution converging to the full
product Haar law. Invariant measurements are unchanged by those
extra scalar phases.
-/

@[expose] public section
noncomputable section

open MeasureTheory UnitAddTorus Filter Finset
open scoped Topology

namespace Mbl.LateTime

variable {ι κ : Type*} (s : ι → κ) (E : ι → ℝ)

def shiftedPhases : C(ℝ × UnitAddTorus κ, UnitAddTorus ι) :=
  ⟨fun p => shift s (phases E p.1) p.2,
    (shift_continuous s).comp (((phases_continuous E).comp continuous_fst).prodMk continuous_snd)⟩

/-- Invariance under all choices of one scalar phase per sector. -/
def ShiftInvariant {V : Type*} (s : ι → κ) (f : UnitAddTorus ι → V) : Prop :=
  ∀ x u, f (shift s x u) = f x

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- No nontrivial integer relation between the within-sector energy
differences. -/
def IndependentDifferences (s : ι → κ) (E : ι → ℝ) : Prop :=
  ∀ c : ι → ℤ, (∀ k : κ, ∑ i ∈ univ.filter (fun i => s i = k), c i = 0) →
    (∑ i, (c i : ℝ) * E i) = 0 → c = 0

theorem projected_mean (h : IndependentDifferences s E)
    {f : UnitAddTorus ι → ℂ} (hf : Continuous f) :
    HasMean (fun t => ∫ u, f (shift s (phases E t) u) ∂haar κ) (∫ x, f x ∂haar ι) := by
  let Q : C(ℝ × UnitAddTorus ι, UnitAddTorus ι) := ⟨Prod.snd, continuous_snd⟩
  have hc (c) : HasMean (fun t => observation (haar κ) (shiftedPhases s E) (mFourier c) t -
      observation (haar ι) Q (mFourier c) t) 0 := by
    have hh := (character_balance s E h c).sub (HasMean.const (∫ x, mFourier c x ∂haar ι))
    rw [sub_self] at hh
    exact hh
  have hh : HasMean (fun t => (∫ u, f (shift s (phases E t) u) ∂haar κ) - ∫ x, f x ∂haar ι) 0 :=
    same_average (haar κ) (shiftedPhases s E) (haar ι) Q hc ⟨f,hf⟩
  simpa only [sub_add_cancel, zero_add] using! hh.add (HasMean.const (∫ x, f x ∂haar ι))

theorem projected_real_mean (h : IndependentDifferences s E)
    {f : UnitAddTorus ι → ℝ} (hf : Continuous f) :
    HasMean (fun t => ∫ u, f (shift s (phases E t) u) ∂haar κ) (∫ x, f x ∂haar ι) := by
  have hh := (projected_mean s E h (Complex.continuous_ofReal.comp hf)).map Complex.reCLM
  simpa only [Function.comp_apply, Complex.reCLM_apply, integral_complex_ofReal, Complex.ofReal_re]
    using! hh

theorem independent_phases
    (h : ∀ c : ι → ℤ, (∀ k : κ, ∑ i ∈ univ.filter (fun i => s i = k), c i = 0) →
      (∑ i, (c i : ℝ) * E i) = 0 → c = 0)
    {f : UnitAddTorus ι → ℂ} (hf : Continuous f) (hi : ShiftInvariant s f) :
    HasMean (fun t => f (phases E t)) (∫ x, f x ∂haar ι) := by
  have hh := projected_mean s E h hf
  simp_rw [show ∀ t u, f (shift s (phases E t) u) = f (phases E t) from fun _ _ => hi _ _,
    integral_const, probReal_univ, one_smul] at hh
  exact hh

theorem independent_real_phases (h : IndependentDifferences s E)
    {f : UnitAddTorus ι → ℝ} (hf : Continuous f) (hi : ShiftInvariant s f) :
    HasMean (fun t => f (phases E t)) (∫ x, f x ∂haar ι) := by
  have hh := projected_real_mean s E h hf
  simp_rw [show ∀ t u, f (shift s (phases E t) u) = f (phases E t) from fun _ _ => hi _ _,
    integral_const, probReal_univ, one_smul] at hh
  exact hh

end Mbl.LateTime

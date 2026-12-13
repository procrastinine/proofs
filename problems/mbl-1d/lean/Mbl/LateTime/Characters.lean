module

public import Mbl.LateTime.Phase
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Characters of the energy phases

The angle of a phase is measured in turns. A tuple of integers gives
one Fourier character, whose time frequency is the same integer
combination of the energies. Independent scalar phases added to the
sectors select precisely the characters with zero total weight in
each sector.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory UnitAddTorus
open scoped Topology

namespace Mbl.LateTime

variable {ι κ : Type*}

abbrev haar (ι : Type*) [Fintype ι] : Measure (UnitAddTorus ι) :=
  Measure.pi (fun _ => AddCircle.haarAddCircle)

/-- Phases exp(−itE), in coordinates modulo one. -/
def phases (E : ι → ℝ) (t : ℝ) : UnitAddTorus ι :=
  fun i => ((-t * E i / (2*Real.pi) : ℝ) : UnitAddCircle)

lemma phases_continuous (E : ι → ℝ) : Continuous (phases E) := by
  refine continuous_pi fun i => ?_
  exact (AddCircle.continuous_mk' (1:ℝ)).comp
    (((continuous_id.neg).mul continuous_const).div_const _)

def phaseValue (x : UnitAddCircle) : ℂ := fourier 1 x

lemma phaseValue_continuous : Continuous phaseValue := (fourier 1).continuous

@[simp] lemma norm_phaseValue (x : UnitAddCircle) : ‖phaseValue x‖ = 1 := by
  rw [phaseValue, fourier_one, Circle.norm_coe]

lemma phaseValue_add (x y : UnitAddCircle) :
    phaseValue (x+y) = phaseValue x * phaseValue y := by
  simp only [phaseValue, fourier_one, AddCircle.toCircle_add, Circle.coe_mul]

lemma phaseValue_coe (r : ℝ) :
    phaseValue (r : UnitAddCircle) = Complex.exp (Complex.I * (↑(2*Real.pi*r : ℝ))) := by
  rw [phaseValue, fourier_coe_apply]
  congr 1
  push_cast
  ring

lemma phaseValue_phases (E : ι → ℝ) (t : ℝ) (i : ι) :
    phaseValue (phases E t i) = phase (-E i) t := by
  rw [phases, phaseValue_coe, phase]
  congr 1
  rw [mul_div_cancel₀ _ (by positivity)]
  push_cast
  ring

/-- Multiplication by the same scalar phase within each sector. -/
def shift (s : ι → κ) (x : UnitAddTorus ι) (u : UnitAddTorus κ) : UnitAddTorus ι :=
  fun i => x i + u (s i)

lemma shift_continuous (s : ι → κ) :
    Continuous (fun p : UnitAddTorus ι × UnitAddTorus κ => shift s p.1 p.2) := by
  refine continuous_pi fun i => ?_
  exact ((continuous_apply i).comp continuous_fst).add
    ((continuous_apply (s i)).comp continuous_snd)

variable [Fintype ι]

def frequency (E : ι → ℝ) (c : ι → ℤ) := ∑ i, (c i : ℝ) * E i

lemma character_phases (E : ι → ℝ) (c : ι → ℤ) (t : ℝ) :
    mFourier c (phases E t) = phase (-(frequency E c)) t := by
  simp only [mFourier, ContinuousMap.coe_mk, phases, fourier_coe_apply, ← Complex.exp_sum,
    phase, frequency]
  congr 1
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

lemma character_add (c : ι → ℤ) (x y : UnitAddTorus ι) :
    mFourier c (x+y) = mFourier c x * mFourier c y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, zsmul_add,
    AddCircle.toCircle_add, Circle.coe_mul, prod_mul_distrib]

lemma character_haar (c : ι → ℤ) [DecidableEq ι] :
    (∫ x, mFourier c x ∂haar ι) = if c = 0 then 1 else 0 := by
  have hh := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := ι))) 0 c
  simpa only [mFourierLp, ContinuousMap.inner_toLp, mFourier_zero,
    ContinuousMap.one_apply, map_one, mul_one, eq_comm] using! hh

variable [DecidableEq κ]

def sectorWeight (s : ι → κ) (c : ι → ℤ) (k : κ) :=
  ∑ i ∈ univ.filter (fun i => s i = k), c i

omit [Fintype ι] in
private lemma fourier_sum (c : ι → ℤ) (u : UnitAddCircle) (t : Finset ι) :
    fourier (∑ i ∈ t, c i) u = ∏ i ∈ t, fourier (c i) u := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty,fourier_zero]
  | @insert a t ha ih => rw [sum_insert ha,prod_insert ha,fourier_add,ih]

variable [Fintype κ]

lemma character_shift (s : ι → κ) (c : ι → ℤ) (x : UnitAddTorus ι) (u : UnitAddTorus κ) :
    mFourier c (shift s x u) = mFourier c x * mFourier (sectorWeight s c) u := by
  rw [show shift s x u = x + fun i => u (s i) from rfl, character_add]
  congr 1
  simp only [mFourier, ContinuousMap.coe_mk, sectorWeight, fourier_sum]
  rw [← Finset.prod_fiberwise univ s (fun i => fourier (c i) (u (s i)))]
  refine prod_congr rfl fun k _ => prod_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

/-- Arbitrary phase labels, with a separate scalar for each sector. -/
def projected (s : ι → κ) (f : UnitAddTorus ι → ℂ) (x : UnitAddTorus ι) :=
  ∫ u, f (shift s x u) ∂haar κ

theorem projected_character (s : ι → κ) (c : ι → ℤ) (x : UnitAddTorus ι) :
    projected s (mFourier c) x = if sectorWeight s c = 0 then mFourier c x else 0 := by
  simp_rw [projected, character_shift]
  rw [integral_const_mul, character_haar, mul_ite, mul_one, mul_zero]

variable [DecidableEq ι]

theorem character_balance (s : ι → κ) (E : ι → ℝ)
    (h : ∀ c : ι → ℤ, (∀ k : κ, ∑ i ∈ univ.filter (fun i => s i = k), c i = 0) →
      (∑ i, (c i : ℝ) * E i) = 0 → c = 0) (c : ι → ℤ) :
    HasMean (fun t => projected s (mFourier c) (phases E t)) (∫ x, mFourier c x ∂haar ι) := by
  simp_rw [projected_character, character_phases, character_haar]
  by_cases hc : c = 0
  · subst c
    have hz : sectorWeight s 0 = 0 := by ext; simp [sectorWeight]
    simp only [hz, ite_true, show frequency E 0 = 0 by simp [frequency], neg_zero, phase_zero]
    exact HasMean.const (1:ℂ)
  rw [ite_eq_right hc]
  by_cases hw : sectorWeight s c = 0
  · have hf : -frequency E c ≠ 0 :=
      neg_ne_zero.mpr (fun hh => hc (h c (fun k => congrFun hw k) hh))
    simp only [ite_eq_left hw]
    simpa only [ite_eq_right hf] using phase_mean (-frequency E c)
  simp only [ite_eq_right hw]
  exact HasMean.const 0

end Mbl.LateTime

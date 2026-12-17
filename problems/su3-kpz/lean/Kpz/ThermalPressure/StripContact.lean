import Kpz.ThermalPressure.StripObserve

/-!
# The algebraic contact on a flow evaluated inside the rapidity strip
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Jet Set ThermalHierarchy
variable {A C t : ℝ} {f : ℂ → ℂ}

/-- The scalar observation when the rapidity lift is tested on a momentum interval. -/
def observation (c : Flows) (r : ℕ) (f : ℂ → ℂ) :=
  ∑ j ∈ c.support, c j * iteratedDeriv (j+r) (fun y : ℝ => (f y).re) 0

lemma stripProfile_jet (c : Flows) (r : ℕ) (x : ℝ) :
    stripProfile c r x = ∑ j ∈ c.support, c j * stripJet (j+r) 1 x := by
  simp only [stripProfile_apply,stripJet_one,mul_assoc]

lemma stripProfile_linear (c : Flows) (r : ℕ) :
    Integrable (fun x => stripProfile c r x * (1+|x|)) := by
  simp_rw [stripProfile_jet,Finset.sum_mul,mul_assoc]
  exact integrable_finsetSum _ fun j _ =>
    (stripJet_linear (j+r) (by norm_num : (1:ℝ) ∈ Icc (1/2:ℝ) 1)).const_mul (c j)

theorem contact_correction (c : Flows) (r : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (1/2:ℝ) 1, ∀ {C : ℝ} {f : ℂ → ℂ},
      Strip.Bounds f t C → ∀ {A : ℝ}, LinearTest (Strip.sides f t) A →
      |(∫ x, stripProfile c r x * Strip.sides f t x) - observation c r f| ≤ D*(1-t)*A := by
  choose D hD hd using central_correction
  refine ⟨∑ j ∈ c.support, |c j| * D (j+r), Finset.sum_nonneg
    (fun j _ => mul_nonneg (abs_nonneg _) (hD _)), fun t ht C f hf A hw => ?_⟩
  have hi (j : ℕ) : Integrable (fun x => c j * (stripJet (j+r) 1 x * Strip.sides f t x)) :=
    (hw.integrable (stripJet_linear (j+r) (by norm_num : (1:ℝ) ∈ Icc (1/2:ℝ) 1))).const_mul _
  simp_rw [stripProfile_jet,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ fun j _ => hi j,observation,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_const_mul,←mul_sub,abs_mul,←mul_assoc (D _)]
  exact mul_le_mul_of_nonneg_left (hd (j+r) t ht hf hw) (abs_nonneg _)

end Kpz.ThermalPressure

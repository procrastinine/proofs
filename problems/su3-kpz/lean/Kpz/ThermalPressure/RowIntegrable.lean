import Kpz.ThermalPressure.RowLinearTest

/-!
# Absolute integrability for the transfer at fixed width
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


namespace RowSum

variable {M : ℝ} {C : Cutoff} {i j : RowIndex d}

open scoped ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b c : Ω → ℂ} {L K : ℝ}

open PhaseEnergy Finset
variable {F : RowIndex d → Ω → ℂ → ℂ} {R D T B : ℝ}

variable {P W X Y : Family d} {r p q : ℕ} {J : ℂ} {A : ℝ}
attribute [local irreducible] stripPhase

namespace Window

variable (hw : Window μ F M R D T B) (hs : WeightLaw P W r J)
include hw hs

lemma edge_integrable (Z : Jet.Test Ω) (C : Cutoff) (hm : 1 ≤ M) (i : RowIndex d) :
    Integrable (edgeTerm μ Z F P W r C M i) := by
  have hb : Integrable (fun x => bandDensity P W r C M (i,x) * (1+|x|)) := by
    simp_rw [←boundary_eq P W r C hm,boundary,sum_mul]
    refine integrable_finsetSum (H i) fun j _ => ?_
    simp_rw [mul_assoc]
    exact (along_linear hs j).const_mul _
  exact (hw.signal_test Z i).integrable hb

lemma paired_integrable (Z : Jet.Test Ω) (hi : i ∈ rowSupport d M) :
    Integrable (fun x => g W r i x * paired μ Z (F i) T x) := by
  have hp := hw.energy i hi
  exact (bounded_test (hp.paired_measurable Z) measureReal_nonneg
    (hp.paired_bound hw.aperture Z)).integrable (main_linear hs i)

lemma discrepancy_integrable (Z : Jet.Test Ω) (hi : i ∈ rowSupport d M) :
    Integrable (discrepancy μ Z F P W r T i) :=
  (hw.paired_integrable hs Z hi).sub
    (((hw.pair_test Z i (H i)).integrable (along_linear hs i)).add
      ((hw.pair_test Z i (V i)).integrable (across_linear hs i)))

lemma charge_integrable (Z : Jet.Test Ω) (hi : i ∈ rowSupport d M) :
    Integrable (chargeTerm μ Z F P W r T i) :=
  (hw.paired_integrable hs Z hi).sub
    (((hw.energy i hi).bounds (hw.regular i).lift Z hw.aperture).2.1.integrable
      (drift_linear hs i))

open ThermalHierarchy
variable {site : RowIndex d} {c : Flows}

lemma error_integrable (Z : Jet.Test Ω) (hk : KernelIdentity site P W c r)
    (C : Cutoff) (hm : 1 ≤ M) (hi : i ∈ rowSupport d M) :
    Integrable (remainder μ Z F P W r C M T i) :=
  ((((hw.charge_integrable hs Z hi).sub (hw.discrepancy_integrable hs Z hi)).add
    ((hk.mass hs i).1.mul_const _)).const_mul _).sub (hw.edge_integrable hs Z C hm i)

lemma error_integral (Z : Jet.Test Ω) (hk : KernelIdentity site P W c r)
    (C : Cutoff) (hm : 1 ≤ M) (hi : i ∈ rowSupport d M) :
    (∫ x, remainder μ Z F P W r C M T i x) =
      C.atScale M (width i)*((∫ x, chargeTerm μ Z F P W r T i x) -
        (∫ x, discrepancy μ Z F P W r T i x) +
        (if i = site ∧ r = 0 then -c 0 else 0) * axisError μ Z (F i) 0) -
      ∫ x, edgeTerm μ Z F P W r C M i x := by
  have ha := hw.charge_integrable hs Z hi
  have hb := hw.discrepancy_integrable hs Z hi
  have hc : Integrable (contact μ Z F P W r i) := (hk.mass hs i).1.mul_const _
  have had : Integrable (fun x => chargeTerm μ Z F P W r T i x -
      discrepancy μ Z F P W r T i x) := ha.sub hb
  have hadd : Integrable (fun x => chargeTerm μ Z F P W r T i x -
      discrepancy μ Z F P W r T i x + contact μ Z F P W r i x) := had.add hc
  simp only [remainder]
  rw [integral_sub (hadd.const_mul _) (hw.edge_integrable hs Z C hm i),integral_const_mul,
    integral_add had hc,integral_sub ha hb]
  simp only [contact,integral_mul_const,(hk.mass hs i).2]

end Window

end RowSum

end Kpz.ThermalPressure

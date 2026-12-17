import Kpz.ThermalPressure.RowIntegrable

/-!
# The integrated error across the cutoff lattice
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

open ThermalHierarchy
variable {site : RowIndex d} {c : Flows}

def bill (d : ℕ) (M A : ℝ) (J : ℂ) (r : ℕ) :=
  ∑ i ∈ rowSupport d M, π * price A J i / width i ^ r

def sumTest (C : Cutoff) (M : ℝ) (f : RowIndex d → ℝ → ℝ) :=
  ∑ i ∈ rowSupport d M, C.atScale M (width i) * ∫ x, f i x

def boundaryTest (μ : Measure Ω) (Z : Jet.Test Ω) (F : RowIndex d → Ω → ℂ → ℂ)
    (P W : Family d) (r : ℕ) (C : Cutoff) (M : ℝ) :=
  ∑ i ∈ rowSupport d M, ∫ x, edgeTerm μ Z F P W r C M i x

lemma active (h : width site ≤ M) : site ∈ rowSupport d M := by
  rw [rowSupport,mem_product,mem_range]
  refine ⟨mem_univ _,Nat.le_floor ?_⟩
  rw [Nat.cast_succ]
  have hm := width_one site
  change width site ≤ 3*M
  linarith

lemma mask_cost (C : Cutoff) (M s x : ℝ) : |C.atScale M s*x| ≤ |x| := by
  have ha : |C.atScale M s| ≤ 1 :=
    abs_le.mpr ⟨(by norm_num : -(1:ℝ) ≤ 0).trans (C.range _).1,(C.range _).2⟩
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ha

namespace Window
variable (hw : Window μ F M R D T B) (hs : Shape P W r J A)
    (hk : KernelIdentity site P W c r) (hl : WeightLaw P W r J)
include hw hk hl

lemma integral_identity (Z : Jet.Test Ω) (C : Cutoff) (hm : width site ≤ M) :
    ∑ i ∈ rowSupport d M, ∫ x, remainder μ Z F P W r C M T i x =
      sumTest C M (chargeTerm μ Z F P W r T) - sumTest C M (discrepancy μ Z F P W r T) +
      (if r = 0 then -c 0 else 0) * axisError μ Z (F site) 0 -
      boundaryTest μ Z F P W r C M := by
  have hp := (width_one site).trans hm
  rw [sum_congr rfl (fun i hi => hw.error_integral hl Z hk C hp hi)]
  simp only [sumTest,boundaryTest,mul_add,mul_sub,sum_sub_distrib,sum_add_distrib]
  congr 2
  rw [sum_eq_single_of_mem site (active hm)]
  · simp [C.scale_left (by linarith : 0 < M) hm]
  · intro i _ hi
    simp [hi]

include hs

lemma sum_estimate (Z : Jet.Test Ω) (hc : MaskStep C K) (hm : 1 ≤ M) :
    |∑ i ∈ rowSupport d M, ∫ x, remainder μ Z F P W r C M T i x| ≤
      (K+11)*D^2*bill d M A J r := by
  have hf := fun i : RowIndex d => density_integral hs.nonneg J r i
  have hg := fun i => (hf i).1.const_mul ((K+11)*D^2)
  have hi := integrable_finsetSum (rowSupport d M) (fun i _ => hg i)
  rw [← integral_finsetSum _ (fun i hi => hw.error_integrable hl Z hk C hm hi),←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact hw.estimate hs Z hc hm x
  rw [integral_finsetSum _ (fun i _ => hg i),bill,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [integral_const_mul]
  have := hc.1
  exact mul_le_mul_of_nonneg_left (hf i).2 (by positivity)

end Window

end RowSum

end Kpz.ThermalPressure

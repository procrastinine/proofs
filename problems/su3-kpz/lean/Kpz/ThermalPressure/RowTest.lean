import Kpz.ThermalPressure.RowNonlinear

/-!
# The tested fusion error and the boundary term on the full width interval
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

def chargeTerm (μ : Measure Ω) (Z : Jet.Test Ω) (F : RowIndex d → Ω → ℂ → ℂ)
    (P W : Family d) (r : ℕ) (T : ℝ) (i : RowIndex d) (x : ℝ) :=
  g W r i x * paired μ Z (F i) T x - regularDrift P W r i x * realLift μ Z (F i) x

/-- The only remaining comparison on the fusion channels is linear in the
test and smeared on the real axis. -/
def discrepancy (μ : Measure Ω) (Z : Jet.Test Ω) (F : RowIndex d → Ω → ℂ → ℂ)
    (P W : Family d) (r : ℕ) (T : ℝ) (i : RowIndex d) (x : ℝ) :=
  g W r i x * paired μ Z (F i) T x - combined μ Z F P W r x i

def contact (μ : Measure Ω) (Z : Jet.Test Ω) (F : RowIndex d → Ω → ℂ → ℂ)
    (P W : Family d) (r : ℕ) (i : RowIndex d) (x : ℝ) :=
  regularDrift P W r i x * axisError μ Z (F i) 0

def edgeTerm (μ : Measure Ω) (Z : Jet.Test Ω) (F : RowIndex d → Ω → ℂ → ℂ)
    (P W : Family d) (r : ℕ) (C : Cutoff) (M : ℝ) (i : RowIndex d) (x : ℝ) :=
  bandDensity P W r C M (i,x) * signal μ Z F x i

def remainder (μ : Measure Ω) (Z : Jet.Test Ω) (F : RowIndex d → Ω → ℂ → ℂ)
    (P W : Family d) (r : ℕ) (C : Cutoff) (M T : ℝ) (i : RowIndex d) (x : ℝ) :=
  C.atScale M (width i) * (chargeTerm μ Z F P W r T i x -
    discrepancy μ Z F P W r T i x + contact μ Z F P W r i x) -
    edgeTerm μ Z F P W r C M i x

namespace Window

variable (hw : Window μ F M R D T B) (hs : Shape P W r J A)
include hw

lemma signal_eq (Z : Jet.Test Ω) (i : RowIndex d) (x : ℝ) :
    signal μ Z F x i = axisSignal μ Z (F i) x := ((hw.regular i).real Z x).symm

lemma transport (Z : Jet.Test Ω) (P W : Family d) (r : ℕ)
    (C : Cutoff) (hm : 1 ≤ M) (x : ℝ) :
    ∑ i ∈ rowSupport d M, remainder μ Z F P W r C M T i x =
      ∑ i ∈ rowSupport d M, (C.atScale M (width i) *
        ((combined μ Z F P W r x i - linear μ Z F P W r x i) -
        regularDrift P W r i x * (axisError μ Z (F i) x - axisError μ Z (F i) 0)) +
        increment C M (fun j => h P W r j x) i * area μ Z F x i (nextRow i)) := by
  let c := fun i : RowIndex d => C.atScale M (width i)
  let p := fun i => c i * (linear μ Z F P W r x i - regularDrift P W r i x * signal μ Z F x i)
  let a := fun i => increment C M (fun j => h P W r j x) i * area μ Z F x i (nextRow i)
  have ht : ∑ i ∈ rowSupport d M, p i =
      ∑ i ∈ rowSupport d M, (edgeTerm μ Z F P W r C M i x + a i) := by
    have hg := transfer C hm (fun j => h P W r j x) (fun j => v P W r j x)
      (signal μ Z F x) (area μ Z F x) (fun _ _ => wedge_swap _ _ _ _)
    simp only [drift_eq,boundary_eq P W r C hm] at hg
    exact hg
  rw [sum_add_distrib] at ht ⊢
  have hg : ∑ i ∈ rowSupport d M, a i =
      (∑ i ∈ rowSupport d M, p i) - ∑ i ∈ rowSupport d M, edgeTerm μ Z F P W r C M i x :=
    eq_sub_of_add_eq' ht.symm
  rw [hg,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold remainder discrepancy chargeTerm contact p c
  rw [hw.signal_eq]
  simp only [axisError,Pi.sub_apply]
  ring

include hs

theorem estimate (Z : Jet.Test Ω) (hc : MaskStep C K) (hm : 1 ≤ M) (x : ℝ) :
    |∑ i ∈ rowSupport d M, remainder μ Z F P W r C M T i x| ≤
      ∑ i ∈ rowSupport d M, (K+11)*D^2*density A J r i x := by
  rw [hw.transport Z P W r C hm x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [show (K+11)*D^2*density A J r i x = 10*D^2*density A J r i x +
    (K+1)*D^2*density A J r i x by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ (hw.flux hs Z x hi hm hc))
  have ha : |C.atScale M (width i)| ≤ 1 :=
    abs_le.mpr ⟨(by norm_num : -(1:ℝ) ≤ 0).trans (C.range _).1,(C.range _).2⟩
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ha).trans ((abs_sub _ _).trans ?_)
  exact (add_le_add (hw.bilinear hs Z x hi) (hw.tilt hs Z x hi)).trans_eq (by ring)

end Window

end RowSum

end Kpz.ThermalPressure

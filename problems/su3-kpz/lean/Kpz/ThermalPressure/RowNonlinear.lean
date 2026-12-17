import Kpz.ThermalPressure.RowOrigin

/-!
# The nonlinear remainder at a fixed width and rapidity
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

def signal (μ : Measure Ω) (Z : Jet.Test Ω) (F : RowIndex d → Ω → ℂ → ℂ)
    (x : ℝ) (i : RowIndex d) := entry μ Z (atReal F x i)

def area (μ : Measure Ω) (Z : Jet.Test Ω) (F : RowIndex d → Ω → ℂ → ℂ)
    (x : ℝ) (i j : RowIndex d) := wedge μ Z (atReal F x i) (atReal F x j)

def combined (μ : Measure Ω) (Z : Jet.Test Ω) (F : RowIndex d → Ω → ℂ → ℂ)
    (P W : Family d) (r : ℕ) (x : ℝ) (i : RowIndex d) :=
  h P W r i x * coupled μ Z (atReal F x i) (atReal F x) (H i) +
    v P W r i x * coupled μ Z (atReal F x i) (atReal F x) (V i)

def linear (μ : Measure Ω) (Z : Jet.Test Ω) (F : RowIndex d → Ω → ℂ → ℂ)
    (P W : Family d) (r : ℕ) (x : ℝ) (i : RowIndex d) :=
  linearized (fun j => h P W r j x) (fun j => v P W r j x)
    (signal μ Z F x) (area μ Z F x) i

lemma Window.bilinear (hw : Window μ F M R D T B) (hs : Shape P W r J A)
    (Z : Jet.Test Ω) (x : ℝ) (hi : i ∈ rowSupport d M) :
    |combined μ Z F P W r x i - linear μ Z F P W r x i| ≤
    9*D^2*density A J r i x := by
  have hu := width_pos i
  have hp := price_nonneg hs.nonneg J i
  unfold combined linear linearized
  rw [add_sub_add_comm,←mul_sub,←mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add
    (mul_le_mul (hs.along i x) (hw.forward hi Z x) (abs_nonneg _) (by positivity))
    (mul_le_mul (hs.across i x) (hw.transverse hi Z x) (abs_nonneg _) (by positivity))
    ).trans_eq ?_
  unfold density
  rw [pow_add,pow_add]
  field_simp
  ring

lemma Window.tilt (hw : Window μ F M R D T B) (hs : Shape P W r J A)
    (Z : Jet.Test Ω) (x : ℝ) (hi : i ∈ rowSupport d M) :
    |regularDrift P W r i x * (axisError μ Z (F i) x - axisError μ Z (F i) 0)| ≤
      D^2*density A J r i x := by
  have hu := width_pos i
  have hp := price_nonneg hs.nonneg J i
  rw [abs_mul]
  refine (mul_le_mul (hs.regular i x) (hw.lift_gap hi Z x) (abs_nonneg _)
    (by positivity)).trans_eq ?_
  unfold density
  rw [pow_add,pow_add]
  field_simp

lemma Window.flux (hw : Window μ F M R D T B) (hs : Shape P W r J A)
    (Z : Jet.Test Ω) (x : ℝ) (hi : i ∈ rowSupport d M) (hm : 1 ≤ M)
    (hc : MaskStep C K) :
    |increment C M (fun j => h P W r j x) i * area μ Z F x i (nextRow i)| ≤
      (K+1)*D^2*density A J r i x := by
  have hu := width_pos i
  have hp := price_nonneg hs.nonneg J i
  have hk := hc.1
  rw [abs_mul]
  refine (mul_le_mul (hs.mask hc hm i x) (hw.cross hi Z x) (abs_nonneg _)
    (by positivity)).trans_eq ?_
  unfold density
  rw [pow_add,pow_add]
  field_simp

end RowSum

end Kpz.ThermalPressure

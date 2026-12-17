import Kpz.Profile.JetNeighbours
import Kpz.Profile.JetMean

/-!
# Strip fusion on the rectangular lattice
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


abbrev Family (d : ℕ) := RowIndex d → ℂ → ℂ
abbrev Field (d : ℕ) := RowIndex d → ℝ → ℝ

/-- The width coordinate in the lattice starts from zero at the first rectangle. -/
def width (i : RowIndex d) : ℝ := i.2 + 1

def H (i : RowIndex d) : Finset (RowIndex d) :=
  if i.2 = 0 then {(i.1,1)} else {(i.1,i.2+1),(i.1,i.2-1)}

def V (i : RowIndex d) : Finset (RowIndex d) :=
  (Finset.univ.filter fun b : Jet.Plane d =>
      b.val + 1 = i.1.val ∨ i.1.val + 1 = b.val).image fun b => (b,i.2)

def horizontal (f : Field d) (i : RowIndex d) (u : ℝ) := ∑ j ∈ H i, f j u
def vertical (f : Field d) (i : RowIndex d) (u : ℝ) := ∑ j ∈ V i, f j u

def amplitude (a : Jet.Plane d) : ℝ := (height a:ℝ) * (d - (height a:ℝ))

def base (i : RowIndex d) : ℝ := branch d (height i.1) (width i)

def logarithm (z : Family d) : Field d := fun i u => Real.log (z i u).re

/-- The constant boundary ratios are one. They are omitted from products. -/
def Equation (z : Family d) (source : Field d) : Prop :=
  ∀ (i : RowIndex d) (u : ℝ),
    z i ((u:ℂ) + Complex.I/2) * z i ((u:ℂ) - Complex.I/2) =
      ((1 - base i) * Real.exp (-base i * source i u) : ℝ) *
        (∏ j ∈ H i, z j u) +
      (base i * Real.exp ((1-base i) * source i u) : ℝ) *
        (∏ j ∈ V i, z j u)

/-- The real-axis logarithm of the ratio of the two terms, after
removing the trace-state odds. -/
def tilt (f source : Field d) : Field d :=
  fun i u => vertical f i u - horizontal f i u + source i u

def tilted (p x : ℝ) := p * Real.exp x / ((1-p) + p * Real.exp x)

def probability (z : Family d) (source : Field d) : Field d :=
  fun i u => tilted (base i) (tilt (logarithm z) source i u)

lemma width_pos (i : RowIndex d) : 0 < width i := by unfold width; positivity

lemma amplitude_one (a : Jet.Plane d) : 1 ≤ amplitude a := by
  have hh : (1:ℝ) ≤ height a := by exact_mod_cast height_pos a
  have ht : (height a:ℝ) + 1 ≤ d := by exact_mod_cast height_lt a
  exact one_le_mul_of_one_le_of_one_le hh (by linarith)

lemma base_mem (i : RowIndex d) : base i ∈ Set.Ioo (0:ℝ) 1 := by
  refine ⟨?_,(Jet.probability i.1 i.2).2⟩
  have hh := width_pos i
  have hx : 0 < (d:ℝ) - height i.1 := sub_pos.mpr (by exact_mod_cast height_lt i.1)
  have hm : 0 < width i + d - height i.1 := by linarith
  exact div_pos (zero_lt_one.trans_le (amplitude_one i.1)) (mul_pos (by positivity) hm)

lemma tilted_mem {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (x : ℝ) :
    tilted p x ∈ Set.Ioo (0:ℝ) 1 := by
  have h₀ := hp.1
  have h₁ := sub_pos.mpr hp.2
  unfold tilted
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

lemma probability_mem (z : Family d) (source : Field d) (i : RowIndex d) (u : ℝ) :
    probability z source i u ∈ Set.Ioo (0:ℝ) 1 :=
  tilted_mem (base_mem i) _

end Kpz.ThermalState.Fusion

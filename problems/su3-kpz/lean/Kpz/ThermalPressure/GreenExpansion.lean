import Kpz.ThermalPressure.WidthDerivative

/-!
# The Green asymptotic of the logarithmic mixture and its variations
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open ThermalHierarchy

variable {F G M : Family d} {J μ : ℂ}
    {site : RowIndex d} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}

/-- A uniform expansion with a holomorphic continuation on the large
rapidity discs. `greenFamily` includes the factor 2π. -/
def GreenExpansion (F : Family d) (J : ℂ) : Prop :=
  ∃ Y, Agrees Y F ∧ Hol Y ∧ WidthBounds 5 (Y-J • greenFamily)

lemma Agrees.charge (h : Agrees F G) (M : Family d) :
    Agrees (ThermalPressure.charge F M) (ThermalPressure.charge G M) := by
  refine (Remote.around h).mono fun i z he hz => ?_
  have hv : ver F i z = ver G i z := Finset.sum_congr rfl fun j hj => he j (ver_touching i j hj) hz
  have hh : hor F i z = hor G i z := Finset.sum_congr rfl fun j hj => he j (hor_touching i j hj) hz
  simp only [ThermalPressure.charge,Pi.add_apply,Pi.sub_apply,hv,hh]

lemma WidthExpansion.charge (h : WidthExpansion F J) (hm : Hol M)
    (hs : WidthBounds 5 (M-μ • greenFamily)) :
    GreenExpansion (ThermalPressure.charge F M) (μ-2/d*J) := by
  obtain ⟨Y,hy,ho,hf⟩ := h
  exact ⟨_,hy.charge M,(ho.hol.ver.sub ho.hol.hor).add hm,charge_balance ⟨ho.error,hf⟩ hs⟩

/-- The formula applies to the logarithm along a line and to either
of its two variations, with the corresponding differentiated source.
For the second variation use the zero flow. -/
theorem WidthExpansion.green (h : WidthExpansion F J)
    (hm : SourceModel site atoms edge) (c : Flows) :
    GreenExpansion (ThermalPressure.charge F (rationalSource (siteSource site atoms edge) c))
      (ratio d (site.1.val+1) (site.2+1) * c 0 - 2/d*J) :=
  h.charge (rational_far hm c).hol (green_source hm c)

lemma GreenExpansion.add (h : GreenExpansion F J) (g : GreenExpansion G μ) :
    GreenExpansion (F+G) (J+μ) := by
  obtain ⟨X,hx,ha,hb⟩ := h
  obtain ⟨Y,hy,hc,hd⟩ := g
  exact ⟨X+Y,(Remote.and hx hy).mono fun _ _ he hz => congrArg₂ (·+·) (he.1 hz) (he.2 hz),
    ha.add hc,by rw [add_smul,add_sub_add_comm];exact hb.add hd⟩

lemma GreenExpansion.smul (h : GreenExpansion F J) (c : ℂ) :
    GreenExpansion (c • F) (c*J) := by
  obtain ⟨X,hx,ha,hb⟩ := h
  exact ⟨c • X,Remote.mono hx fun _ _ he hz => congrArg (c * ·) (he hz),
    ha.smul c,by rw [mul_smul,←smul_sub];exact hb.smul c⟩


end Kpz.ThermalPressure

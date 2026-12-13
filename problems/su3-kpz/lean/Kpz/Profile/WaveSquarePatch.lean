module

public import Kpz.Profile.WaveSquareAct

/-!
# Integrating on a translated arc

Each interval of length at most one turn has its own half-open coordinate
chart. This convention keeps the integration formula exact even at length
one and for arcs that cross the point used in another chart.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def chart (x : ℝ) (z : Point) : ℝ :=
  2*π * (((AddCircle.measurableEquivIoc 1 (x/(2*π))) z).val - 1/2) - x

def arc (x a : ℝ) := chart x ⁻¹' Ioc (-a) a

lemma measurable_arc (x a : ℝ) : MeasurableSet (arc x a) := by
  refine measurableSet_Ioc.preimage ?_
  unfold chart
  fun_prop

lemma phase_coord (x t : ℝ) (ht : t ∈ Ioc (-π) π) : chart x (phase (x+t)) = t := by
  have h : (x+t)/(2*π) + 1/2 ∈ Ioc (x/(2*π)) (x/(2*π)+1) := by
    obtain ⟨h₁,h₂⟩ := ht
    constructor <;> field_simp <;> linarith
  change 2*π * (((AddCircle.equivIoc 1 (x/(2*π)))
    (((x+t)/(2*π) + 1/2:ℝ):Point)).val - 1/2) - x = _
  rw [AddCircle.equivIoc_coe_eq h]
  dsimp only
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma arc_integral (f : Point → E) (x : ℝ) {a : ℝ} (ha : a ≤ π) :
    (∫ t in Ioc (-a) a, f (phase (x+t))) = (2*π) • ∫ z in arc x a, f z ∂law := by
  rw [← integral_indicator (measurable_arc x a),← full_turn _ x]
  have hs : Ioc (-π) π ∩ Ioc (-a) a = Ioc (-a) a :=
    inter_eq_right.mpr (Ioc_subset_Ioc (neg_le_neg ha) ha)
  have hi := setIntegral_indicator (μ:=volume) (f:=fun t => f (phase (x+t))) (s:=Ioc (-π) π)
      (t:=Ioc (-a) a) measurableSet_Ioc
  rw [hs] at hi
  rw [← hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [indicator,arc,mem_preimage,phase_coord x t ht]

end Kpz.Profile.UniformColour.Certificate.Square.Circle



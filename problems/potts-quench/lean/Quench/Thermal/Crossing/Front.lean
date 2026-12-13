module

public import Quench.Thermal.Crossing.Analytic
public import Quench.Thermal.AngularFront

/-!
# Spacelike reality of a spatial spectral measure from rotated traces
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal

open Complex Metric Set
open scoped Real
open Potts.HarmonicBox

variable {a b r d t B C : ℝ} {z : ℂ} {n : ℕ}

open MeasureTheory

theorem RotatedTraces.front {F : ℕ → ℝ → ℂ → ℂ} {τ : Measure Transfer}
    (H : RotatedTraces F (spatial τ)) (h : TransferGrowth τ b) (hb : b < 2) :
    AngularFront τ := by
  intro f g hf hg
  refine tendsto_nhds_unique (h.packet_limit hb hf hg) (damped_limit_of_bound ?_ hf hg)
  intro a ha
  obtain ⟨r,A,hr,_,hu⟩ := H.spacelike ha
  refine ⟨A,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with x hx hx'
  intro q hq hq'
  have hz : |centerTime q.1 q.2| + |π-centerAngle q.1 q.2| ≤ a := by
    simpa only [translate_im,ofReal_im,zero_add,ofReal_re] using center_bound hq hq' x
  rw [centerIm,Real.norm_eq_abs,translate]
  exact hu _ _ _ hz hx hx'

end Quench.Thermal
end

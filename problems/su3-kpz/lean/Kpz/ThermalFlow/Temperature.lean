import Kpz.ThermalFlow.CommonOverlap
import Kpz.YangianBoundary.VelocityReversal

/-!
# A single thermal cancellation set for a Hamiltonian

At fixed chemical potentials the current coefficient is proportional
to the squared length of the spin direction. Its zero set can therefore
be defined without choosing a measured component. Membership can be
tested by a local current or by a reversal of the preceding velocity.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open Kpz.ThermalCurrent
open scoped Topology

namespace Kpz.Yangian.RationalSquare

open Cells Periodic

variable {N d m : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows} (v : Fin N → ℝ)
    (β : ℝ) (hv : V.act v ≠ 0)


section

variable (Q : RationalSquare V)

/-- A vanishing thermal coefficient in at least one nonzero spin
direction. -/
def thermalZeros (c : Flows) : Set ℝ :=
  {b | ∃ w : Fin N → ℝ, V.act w ≠ 0 ∧ overlap (Q.moment w) G.Cadj c b = 0}

include hv in
theorem mem_thermalZeros :
    β ∈ Q.thermalZeros c ↔ overlap (Q.moment v) G.Cadj c β = 0 := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact (Q.common_overlap v hv w hw c β).mp h
  · exact fun h => ⟨v,hv,h⟩

include hv in
theorem thermalZeros_window [NeZero m] (hc : width c + 1 ≤ m) :
    β ∈ Q.thermalZeros c ↔ Tendsto (Q.windowOverlap hc v β) atTop (𝓝 0) := by
  rw [Q.microscopic_zero,Q.mem_thermalZeros v β hv]

theorem thermalZeros_subsingleton (hc : c ≠ 0) : (Q.thermalZeros c).Subsingleton := by
  rintro b ⟨w,hw,hb⟩ b' hb'
  exact ((Q.statics w hw).cancellation hc hb).2.1 b' |>.mp
    ((Q.mem_thermalZeros w b' hw).mp hb') |>.symm

include hv in
theorem thermalZeros_simple (hc : c ≠ 0) (hb : β ∈ Q.thermalZeros c) :
    deriv (overlap (Q.moment v) G.Cadj c) β < 0 ∧
    (0 < β ↔ 0 < c 0) ∧ (β < 0 ↔ c 0 < 0) := by
  obtain ⟨h,_,hs⟩ := (Q.statics v hv).cancellation hc ((Q.mem_thermalZeros v β hv).mp hb)
  exact ⟨h,hs⟩

include hv in
theorem thermalZeros_trace :
    0 ∈ Q.thermalZeros c ↔ c 0 = 0 := by
  rw [Q.mem_thermalZeros v 0 hv,(Q.statics v hv).trace_overlap]
  exact mul_eq_zero_iff_left (mul_pos (by norm_num) (Q.susceptibility_pos v hv 0)).ne'

include hv in
theorem thermalZeros_flat (hc : c ≠ 0) (hz : c 0 = 0) :
    Q.thermalZeros c = {0} := by
  ext b
  rw [Q.mem_thermalZeros v b hv,(Q.statics v hv).trace_only hc hz,Set.mem_singleton_iff]

variable {h : ℝ}

theorem thermalZeros_exchange (hh : h ≠ 0) :
    Q.thermalZeros (h • axis 0) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro b ⟨w,hw,hb⟩
  have hw' : width (h • axis 0) + 1 ≤ width (h • axis 0) + 1 := le_rfl
  exact Q.pure_exchange w b hw hh hw' ((Q.microscopic_zero hw' w b).mpr hb)

include hv in
theorem thermalZeros_velocity (h : ℝ) (c : Flows) :
    (Q.thermalZeros (h • axis 0 + shift c)).Nonempty ↔
      h = 0 ∨ ∃ x, h * (h + Q.drift v c x / Q.susceptibility v x) < 0 := by
  have hw : width (h • axis 0 + shift c) + 1 ≤ width (h • axis 0 + shift c) + 1 := le_rfl
  simp only [Set.Nonempty,Q.thermalZeros_window v _ hv hw]
  exact Q.velocity_reversal v hv hw

end

end Kpz.Yangian.RationalSquare

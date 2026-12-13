module

public import Quench.Three.Contour.Variation
public import Quench.Three.Contour.Regular
public import Quench.Three.Contour.Punctures

/-!
# Constancy of the logarithmic invariant

The scalar expression is independent of both endpoints and chosen
logarithms, modulo four pi squared. It holds for every finite graph
with symmetric neighbor relation and every difference equation
admitting a chart.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

namespace Recurrence.Chart

variable {ι : Type*} [Fintype ι] {R : Recurrence ι} (H : R.Chart) {z : ℂ}

open Classical

def invariant (z : ℂ) :=
  if h : ∃ c, ∃ A P M, R.Logs z A P M ∧ H.value z A P M = c then h.choose else 0

theorem invariant_eq (hz : z ∈ H.overlap)
    {A P M : ι → ℂ} (h : R.Logs z A P M) : H.invariant z = H.value z A P M := by
  have he : ∃ c, ∃ A P M, R.Logs z A P M ∧ H.value z A P M = c :=
    ⟨_,A,P,M,h,rfl⟩
  rw [invariant,dite_eq_left he]
  obtain ⟨_,_,_,hl,hv⟩ := he.choose_spec
  exact hv.symm.trans (H.choices hz h hl)

theorem invariant_deriv (hz : z ∈ H.overlap) (hr : R.Regular z) :
    HasLocalDeriv H.invariant 0 z := by
  obtain ⟨A,P,M,ha,hp,hm,h⟩ := H.logs_exist hz hr
  have hi := h.self_of_nhds.idle
  refine (H.value_deriv hz ha hp hm hi).congr ?_
  filter_upwards [H.open_overlap.mem_nhds hz,h] with w hw hl
  exact H.invariant_eq hw hl

theorem invariant_constant {w : ℂ} (hz : z ∈ H.overlap) (hw : w ∈ H.overlap)
    (hr : R.Regular z) (hr' : R.Regular w) : H.invariant z = H.invariant w :=
  local_constant_except H.open_overlap H.convex_overlap.isPreconnected H.bad_finite
    (fun _ h hn => H.invariant_deriv h (Classical.byContradiction fun he => hn ⟨h,he⟩))
    hz (fun h => h.2 hr) hw (fun h => h.2 hr')

theorem constant {w : ℂ} (hz : z ∈ H.overlap) (hw : w ∈ H.overlap)
    {A P M A' P' M' : ι → ℂ} (h : R.Logs z A P M) (h' : R.Logs w A' P' M') :
    H.value z A P M = H.value w A' P' M' := by
  rw [← H.invariant_eq hz h, ← H.invariant_eq hw h']
  exact H.invariant_constant hz hw h.regular h'.regular

end Recurrence.Chart

end Quench.Potts.Contour
end

module

public import Kpz.Profile.WaveSquareSmooth
public import Kpz.Profile.WaveSquarePackets

/-!
# Hilbert--Schmidt regularity of the limiting circle kernel

The compact correction is supplied separately at each nonnegative
time. Its Hilbert--Schmidt representative is unique. Its time derivative
follows from the operator equation and the rank-one initial commutator.
-/

@[expose] public section

noncomputable section

open Set

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

lemma nontrivial : Nontrivial Space := ⟨basis 0,0,basis.orthonormal.ne_zero 0⟩

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {e : Basis G Space} {m : ℝ → ℂ × ℂ → ℂ}

namespace Representation

variable (h : Representation e m)

/-- A continuous integral kernel for the correction at time t. -/
def kernel (t : ℝ) : Kernels := by
  by_cases ht : 0 ≤ t
  · exact ⟨(h.correction t ht).choose,(h.correction t ht).choose_spec.continuous⟩
  · exact 0

theorem regular (t : ℝ) (ht : 0 ≤ t) :
    Regular (e.K t - e.K 0) (m t) (h.kernel t) := by
  rw [kernel,dite_eq_left ht]
  exact (h.correction t ht).choose_spec

def path (t : ℝ) := Kernels.lift (h.kernel t)

theorem op_path (t : ℝ) (ht : 0 ≤ t) :
    ideal.op (h.path t) = e.K t - e.K 0 :=
  (h.regular t ht).operator

theorem start : h.path 0 = 0 := by
  apply ideal.faithful
  rw [h.op_path 0 le_rfl,sub_self,map_zero]

theorem differentiable : DifferentiableOn ℝ h.path (Ici 0) := by
  let _ := Circle.nontrivial
  exact ideal.differentiable_of_strong e.unitaryZ
    (Kernels.op_initial h.shift h.initial) h.op_path e.bounded e.evolution

theorem spectrum {g : ℂ × ℂ → ℂ} {c : Kernels} {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ x y, (mode 1 y - mode 1 x) * c (x,y) =
      2 * mode 1 y * (g (mode 1 x,mode 1 y) - 1)) :
    Spectrum (g - m t) (radians (c - h.kernel t)) ‖Kernels.lift c - h.path t‖ := by
  rw [path,← map_sub]
  exact difference hc (h.regular t ht).formula

end Representation

end Kpz.Profile.UniformColour.Certificate.Square.Circle

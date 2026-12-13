module

public import Quench.Potts.Rectangles.TorusBand
public import Quench.Potts.MomentumCone

/-!
# A positive thermal transform for two independent chiral temperatures
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

open Spatial

variable {i j : ℕ}

variable (L : RowLine C (finRotate n)) (S : RowSpectrum C n) {w A : ℝ}

def RowLine.tiltedRate (P : Bulk l) (w : ℝ) :=
  cosh (π*w) * L.rate P + sinh (π*w) * L.momentum

def RowSpectrum.oblique (P : Bulk l) (A w : ℝ) :=
  ∑ i, exp (-A * (n * (S.line i).tiltedRate P w))

omit [Nonempty C] in
theorem RowSpectrum.oblique_expansion (P : Bulk l) (A w : ℝ) :
    S.oblique P A w = ∑ i, exp (-A * (cosh (π*w) * S.scaled P i +
      sinh (π*w) * (n * (S.line i).momentum))) := by
  unfold RowSpectrum.oblique RowSpectrum.scaled RowLine.tiltedRate
  refine sum_congr rfl fun _ _ => ?_
  congr 1
  ring

end Quench.Potts
end

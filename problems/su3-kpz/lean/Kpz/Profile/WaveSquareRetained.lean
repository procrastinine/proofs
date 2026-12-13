module

public import Kpz.Profile.WaveSquareOverlap
public import Kpz.Profile.WaveUniformCompressed

/-!
# Retained columns of a square projection

Deleting j columns raises the first shape of every remaining distance
from 1 to j+1, irrespective of the choice of the two original frames.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {d n p q : ℕ}

lemma product {W : Matrix (Fin d) (Fin n) ℂ} {V : Matrix (Fin n) (Fin p) ℂ}
    (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) : (W*V)ᴴ*(W*V) = 1 := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Wᴴ W,hw,Matrix.one_mul,hv]

theorem retained (W V : Matrix (Fin d) (Fin n) ℂ)
    (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) (hn : n ≤ d)
    (j : ℕ) (hj : j < n) (i : Fin (n-j)) :
    BetaLaw (haar d) (fun G => (Angular.inverseEntry (overlap W V G) j i)⁻¹)
      (j+1) (d-(n-j)+1) := by
  have h := inverse_overlap W (V * Angular.frame (Nat.sub_le n j))
    hw (product hv (Angular.frame_iso _)) (Nat.sub_le _ _) hn i
  rw [show n-(n-j)=j by omega] at h
  simpa only [overlap,gramValue,Angular.inverseEntry,Angular.retained,Matrix.mul_assoc] using h

end Kpz.Profile.UniformColour.Certificate.Square.Rotation

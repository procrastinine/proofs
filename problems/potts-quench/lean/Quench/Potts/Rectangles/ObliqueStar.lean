module

public import Quench.Potts.Rectangles.ObliqueLine

/-!
# Conjugation of the transfer array and the vacuum eigenvalue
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

open Cubic Interpolation

omit [Nonempty C] in
theorem entire_star (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (l : ℝ) (z : ℂ) :
    (entireRow C (finRotate n) l z)ᴴ = (entireRow C (finRotate n) l (star z))ᵀ := by
  rw [entireRow,entireRow,homogeneous_conj,← amplitude_star,star_sub,star_one,
    amplitude_star l z,star_div₀]
  simp [-Complex.ofReal_cos]

theorem Vacuum.entire_star (l : ℝ) (z : ℂ) :
    Ω.line.entireValue l (star z) = star (Ω.line.entireValue l z) := by
  have hs (b a : Fin n → C) :
      entireRow C (finRotate n) l (star z) b a =
        star (entireRow C (finRotate n) l z b a) := by
    exact (congrArg (fun M => M a b) (Potts.entire_star C n l z)).symm
  have hv (i : Fin n → C) : star (Ω.line.v i) = Ω.line.v i :=
    Complex.conj_ofReal _
  rw [RowLine.entireValue,RowLine.entireValue,RowLine.value,RowLine.value,star_div₀,hv]
  simp only [mulVec,dotProduct,hs,star_sum,star_mul,hv,mul_comm]

omit [Nonempty C] in
theorem barePair_star (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (l : ℝ) (z : ℂ) :
    (barePair C n l z)ᴴ = (barePair C n l (star z))ᵀ := by
  have hs : ((shift (finRotate n) (C := C)).map Complex.ofReal)ᴴ =
      ((shift (finRotate n) (C := C)).map Complex.ofReal)ᵀ := by ext;simp
  rw [barePair,barePair,conjTranspose_mul,hs,conjTranspose_pow,entire_star,
    transpose_mul,transpose_pow]

end Quench.Potts
end

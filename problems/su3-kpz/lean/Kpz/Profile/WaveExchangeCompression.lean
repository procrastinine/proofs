import Kpz.Profile.ScatterCreation
import Kpz.Profile.ScatterCompression
import Kpz.Profile.ScatterAction

/-!
# A highest vector compression on one auxiliary register
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


/-- The embedding of the second register with a fixed first vector. -/
def topColumn (κ : Type) [DecidableEq κ] (v : ι → ℂ) : Matrix (ι × κ) κ ℂ :=
  Matrix.of fun p j => if p.2=j then v p.1 else 0

section
variable (v : ι → ℂ) (Y : Matrix κ κ ℂ)

lemma topColumn_vector (w : κ → ℂ) :
    topColumn κ v *ᵥ w = pairVector v w := by
  funext p
  simp [topColumn,mulVec,dotProduct, pairVector,ite_mul]

lemma topColumn_isometry (hv : star v ⬝ᵥ v = 1) : (topColumn κ v)ᴴ * topColumn κ v = 1 := by
  ext i j
  simp only [Matrix.mul_apply,conjTranspose_apply,topColumn,of_apply,Fintype.sum_prod_type,
    apply_ite (star : ℂ → ℂ),star_zero,ite_mul,zero_mul, Matrix.one_apply]
  by_cases h : i=j
  · subst j
    simpa [dotProduct] using hv
  simp [h]

lemma topColumn_aux (A : Matrix ι ι ℂ) :
    auxHom ι κ A * topColumn κ v = topColumn κ (A *ᵥ v) := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun w => ?_
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec, topColumn_vector, pairVector_aux]

lemma topColumn_site :
    siteHom ι κ Y * topColumn κ v = topColumn κ v * Y := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun w => ?_
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec, topColumn_vector, pairVector_site]

lemma topColumn_site_adjoint :
    (topColumn κ v)ᴴ * siteHom ι κ Y = Y * (topColumn κ v)ᴴ := by
  have he := congrArg Matrix.conjTranspose (topColumn_site v Yᴴ)
  simpa only [conjTranspose_mul,← conjTranspose_siteHom,conjTranspose_conjTranspose] using he

lemma topColumn_zero :
    topColumn κ (0 : ι → ℂ) = 0 := by ext; simp [topColumn]

lemma topColumn_smul (z : ℂ) :
    topColumn κ (z • v) = z • topColumn κ v := by
  ext
  simp [topColumn, mul_ite]

end

namespace RectangleModule

variable (U : RectangleModule ι d a t) (R : RectangleModule κ d a s)

def compressTop (M : Matrix (ι × κ) (ι × κ) ℂ) :=
  (topColumn κ U.ξ)ᴴ * M * topColumn κ U.ξ

lemma compressTop_highest {M : Matrix (ι × κ) (ι × κ) ℂ}
    (h : M *ᵥ pairVector U.ξ R.ξ = pairVector U.ξ R.ξ) :
    U.compressTop M *ᵥ R.ξ = R.ξ := by
  rw [compressTop,← mulVec_mulVec,topColumn_vector,← mulVec_mulVec,h,
    ← topColumn_vector, mulVec_mulVec,topColumn_isometry U.ξ U.unit,one_mulVec]

lemma topColumn_inside (i j : Fin d) (hi : i.val < a) :
    (topColumn κ U.ξ)ᴴ * auxHom ι κ (U.X i j) =
      if i=j then (t:ℂ) • (topColumn κ U.ξ)ᴴ else 0 := by
  have he := congrArg Matrix.conjTranspose (topColumn_aux (κ:=κ) U.ξ (U.X j i))
  rw [conjTranspose_mul, conjTranspose_auxHom,U.toPrimitive.star_entry,U.hw.inside i hi j] at he
  rw [he]
  by_cases h : i=j
  · subst j
    simp [topColumn_smul]
  simp [h,Ne.symm h,topColumn_zero]

lemma topColumn_outside (i j : Fin d) (hi : a ≤ i.val) :
    auxHom ι κ (U.X i j) * topColumn κ U.ξ = 0 := by
  rw [topColumn_aux,U.hw.outside _ hi,topColumn_zero]

end RectangleModule


end Kpz.Profile.Scatter

module

public import Kpz.Profile.WaveSquareIsometry
public import Kpz.Profile.WaveUniformDistance

/-!
# Complementary planes for the retained columns

The complement is built pointwise in the full-rank case.
Its columns form an orthonormal basis of the kernel of the
adjoint, so it can be used even when the retained columns
are not orthogonal.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {n k l d : ℕ}

lemma complement (A : Matrix (Fin n) (Fin k) ℂ) (hA : (Aᴴ * A).PosDef)
    (hl : k+l=n) :
    ∃ U : Matrix (Fin n) (Fin l) ℂ, Uᴴ * U = 1 ∧ Uᴴ * A = 0 := by
  let B := Aᴴ.toEuclideanLin
  have hs : Function.Surjective B := by
    have hu : IsUnit (Aᴴ*A).det := isUnit_iff_ne_zero.mpr
      ((posSemidef_conjTranspose_mul_self A).posDef_iff_det_ne_zero.mp hA)
    intro y
    refine ⟨WithLp.toLp 2 (A *ᵥ (Aᴴ * A)⁻¹ *ᵥ y.ofLp),?_⟩
    change WithLp.toLp 2 (Aᴴ *ᵥ A *ᵥ (Aᴴ * A)⁻¹ *ᵥ y.ofLp) = _
    rw [mulVec_mulVec,mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,one_mulVec]
  have ht := B.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin] at ht
  have hL : Module.finrank ℂ (LinearMap.ker B) = l := by omega
  let e := (stdOrthonormalBasis ℂ (LinearMap.ker B)).reindex (finCongr hL)
  let U : Matrix (Fin n) (Fin l) ℂ := Matrix.of fun i j => (e j).val i
  have he : Aᴴ * U = 0 := by
    ext i j : 1
    have hb := LinearMap.mem_ker.mp (e j).property
    exact congrArg (fun y => y.ofLp i) hb
  refine ⟨U,columns_orthonormal.mpr ?_,?_⟩
  · rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp e.orthonormal
  rw [← conjTranspose_eq_zero,conjTranspose_mul,conjTranspose_conjTranspose,he]

lemma column_law {d : ℕ} {i : Fin d} (V : Matrix (Fin n) (Fin d) ℂ)
    (hv : Vᴴ * V = 1) : ∑ t, ‖(V.col i) t‖^2 = 1 := by
  have hh := (columns_orthonormal.mp hv).norm_eq_one i
  rw [← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (V.col i)),hh,one_pow]

lemma isometry_norm {V : Matrix (Fin n) (Fin k) ℂ} (hv : Vᴴ * V = 1) (x : Fin k → ℂ) :
    ∑ i, ‖(V *ᵥ x) i‖^2 = ∑ j, ‖x j‖^2 := by
  apply Complex.ofReal_injective
  rw [← Angular.vector_energy,← Angular.vector_energy,star_mulVec,← dotProduct_mulVec,
    mulVec_mulVec,hv,one_mulVec]

lemma complement_identity {A : Matrix (Fin n) (Fin k) ℂ}
    {F : Matrix (Fin n) (Fin l) ℂ} (ha : Aᴴ * A = 1)
    (hf : Fᴴ * F = 1) (ho : Fᴴ * A = 0) (hl : k+l=n) :
    A*Aᴴ + F*Fᴴ = 1 := by
  have hA : (Aᴴ * A).PosDef := ha ▸ Matrix.PosDef.one
  simpa [Angular.colSpace,ha] using Angular.complementary_columns hA hf ho hl

end Kpz.Profile.UniformColour.Certificate.Square.Rotation

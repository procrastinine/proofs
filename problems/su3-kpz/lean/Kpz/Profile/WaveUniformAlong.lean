module

public import Kpz.Profile.WaveUniformCombine
public import Kpz.Profile.WaveUniformInvariant

/-!
# Updating two nested planes at each site

An invertible product transports a nested pair of planes. Its
thin QR factor supplies a measurable choice of both image frames,
since restricting an upper triangular factor to the first columns
preserves the corresponding subspace.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Angular

open RankOne Square.Rotation

variable {n k : ℕ} {G : SquareMatrix n} {V : PairFrame n k}

theorem QR.carries (hg : G.det ≠ 0) (hv : Vᴴ * V = 1) :
    Carries G V (orth (G*V)) := by
  let M := G*V
  have hM : (Mᴴ * M).PosDef := by
    apply left_gram (C := Vᴴ * G⁻¹)
    rw [Matrix.mul_assoc,show M = G * V from rfl,← Matrix.mul_assoc G⁻¹ G,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg),Matrix.one_mul,hv]
  let W := orth M
  let C := change (Mᴴ * M)
  have hc : C.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse
    (show (Wᴴ * M) * C = 1 from (Matrix.mul_assoc _ _ _).trans (iso hM))
  have he : G * V = W * C⁻¹ := by
    change M = M * C * C⁻¹
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hc),Matrix.mul_one]
  have hu : C⁻¹.BlockTriangular id := upper_inverse (change_upper _)
  refine ⟨iso hM,⟨_,he⟩,C⁻¹.submatrix Fin.castSucc Fin.castSucc,?_⟩
  have hh : G * lowerFrame V = (G * V).submatrix id Fin.castSucc := by
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_id_id]
    rfl
  rw [hh]
  conv_lhs => rw [he]
  ext i j : 1
  rw [submatrix_apply,Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_castSucc,
    hu (show id j.castSucc < id (Fin.last k) from Fin.castSucc_lt_last _),mul_zero,add_zero]
  rfl

variable {Ξ : Type*} [MeasurableSpace Ξ] {G : Ξ → SquareMatrix n}
  {V : Ξ → PairFrame n k}

theorem volume_measurable {U : Ξ → Matrix (Fin n) (Fin k) ℂ}
    (hg : Coefficients G) (hu : Coefficients U) :
    Measurable (fun x => sqVolume (G x) (U x)) := by
  have hf := hg.mul hu
  exact Complex.continuous_re.measurable.comp
    (entries_measurable (hf.adjoint.mul hf).entry continuous_id.matrix_det)

theorem weight_measurable (hg : Coefficients G) (hv : Coefficients V) (a t : ℝ) :
    Measurable (weighted V a G t) := by
  have h : Coefficients (fun x => lowerFrame (V x)) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => hv.entry _ _
  exact measurable_const.mul ((volume_measurable hg hv).div (volume_measurable hg h))

end Kpz.Profile.UniformColour.Certificate.Angular

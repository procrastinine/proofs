module

public import Kpz.Profile.WaveSquareMarginal

/-!
# Independence of the original coordinates

Two orthonormal frames of the same width differ by a left unitary.
Left and right invariance of Haar probability therefore remove both
initial frames from the distribution of the projected matrix.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {n p d : ℕ} {W W' : Matrix (Fin d) (Fin n) ℂ}
  {V V' : Matrix (Fin d) (Fin p) ℂ}

lemma width (hw : Wᴴ * W = 1) : n ≤ d := by
  obtain ⟨_,e,_⟩ := isometry_extension W hw
  simpa using Fintype.card_le_of_injective _ e.injective

lemma complete_frame (hw : Wᴴ * W = 1) :
    ∃ F : Matrix (Fin d) (Fin (d-n)) ℂ, Complementary W F := by
  have hg : (Wᴴ * W).PosDef := by rw [hw]; exact Matrix.PosDef.one
  have hn := width hw
  obtain ⟨F,hf,ho⟩ := complement W hg (show n+(d-n)=d by omega)
  exact ⟨F,hw,hf,ho,by omega⟩

lemma align (hw : Wᴴ * W = 1) (hw' : W'ᴴ * W' = 1) :
    ∃ U : Group d, U.val * W = W' := by
  obtain ⟨F,hf⟩ := complete_frame hw
  obtain ⟨F',hf'⟩ := complete_frame hw'
  let U := W'*Wᴴ + F'*Fᴴ
  have hh : Uᴴ = W*W'ᴴ + F*F'ᴴ := by
    rw [show U = _ from rfl,conjTranspose_add,conjTranspose_mul,
      conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose]
  have hw₁ : Uᴴ * W' = W := by
    rw [hh,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,hw',hf'.ortho,
      Matrix.mul_zero,Matrix.mul_one,add_zero]
  have hf₁ : Uᴴ * F' = F := by
    rw [hh,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,hf'.reverse,hf'.extra,
      Matrix.mul_zero,Matrix.mul_one,zero_add]
  refine ⟨⟨U,mem_unitaryGroup_iff'.mpr ?_⟩,?_⟩
  · change Uᴴ * (W'*Wᴴ + F'*Fᴴ) = 1
    rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,hw₁,hf₁,hf.complete]
  change (W'*Wᴴ + F'*Fᴴ)*W = _
  rw [Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,hw,hf.ortho,
    Matrix.mul_zero,Matrix.mul_one,add_zero]

lemma entries_overlap (W : Matrix (Fin d) (Fin n) ℂ) (V : Matrix (Fin d) (Fin p) ℂ) :
    Measurable (entries (overlap W V)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  exact fun j => ((continuous_overlap W V).matrix_elem i j).measurable

lemma intrinsic (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (hw' : W'ᴴ * W' = 1) (hv' : V'ᴴ * V' = 1) :
    (haar d).map (entries (overlap W V)) = (haar d).map (entries (overlap W' V')) := by
  obtain ⟨L,rfl⟩ := align hw' hw
  obtain ⟨R,rfl⟩ := align hv' hv
  have he : entries (overlap (L.val * W') (R.val * V')) =
      entries (overlap W' V') ∘ ((L⁻¹ * ·) ∘ (· * R)) := by
    funext G
    change (fun i j => ((L.val * W')ᴴ * (G.val * (R.val * V'))) i j) =
      fun i j => (W'ᴴ * (L.valᴴ * (G.val * R.val) * V')) i j
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [he,← Measure.map_map (entries_overlap W' V') (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),map_mul_right_eq_self,map_mul_left_eq_self]

end Kpz.Profile.UniformColour.Certificate.Square.Rotation

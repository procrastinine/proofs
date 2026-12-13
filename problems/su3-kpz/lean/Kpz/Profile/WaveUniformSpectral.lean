module

public import Kpz.Profile.WaveUniformPrincipal
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Ordered unitary factorizations

The Hermitian spectral theorem supplies an orthonormal basis of
right singular vectors in decreasing order. Dividing their images
by their lengths produces the corresponding left singular vectors.
-/

@[expose] public section

noncomputable section

open Matrix Real Set
open scoped ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n : ℕ} {A : SquareMatrix n}

lemma sorted_basis (h : A.IsHermitian) :
    ∃ (U : SquareMatrix n) (s₀ : Fin n → ℝ), Uᴴ * U = 1 ∧ Antitone s₀ ∧
      Uᴴ * A * U = diagonal (fun i => (s₀ i:ℂ)) ∧
      (A.PosDef → ∀ i, 0 < s₀ i) := by
  let e : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n)).symm.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  let V : SquareMatrix n := h.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
  have he : Vᴴ * A * V = diagonal (fun i => (h.eigenvalues i:ℂ)) := by
    simpa only [Unitary.conjStarAlgAut_star_apply,V,Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal,Function.comp_def] using
      h.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨V.submatrix id e,fun i => h.eigenvalues (e i),?_,?_,?_,fun hp i => hp.eigenvalues_pos _⟩
  · rw [conjTranspose_submatrix,← submatrix_mul _ _ _ _ _ Function.bijective_id,hv,
      submatrix_one _ e.injective]
  · intro i j hij
    simp only [IsHermitian.eigenvalues,e,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact h.eigenvalues₀_antitone (show _ ≤ _ from Fin.le_def.mpr hij)
  rw [conjTranspose_submatrix]
  have h₁ : Vᴴ.submatrix e id * A = (Vᴴ * A).submatrix e id := by
    simpa only [submatrix_id_id] using
      (Matrix.submatrix_mul Vᴴ A e id id Function.bijective_id).symm
  rw [h₁,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,he]
  ext i j
  simp [diagonal_apply,e.injective.eq_iff]

private lemma reciprocal {s₀ : Fin n → ℝ} (hp : ∀ i, 0 < s₀ i) :
    let s := diagonal fun i => (√(s₀ i) : ℂ)
    let r := diagonal fun i => ((√(s₀ i))⁻¹ : ℂ)
    rᴴ * diagonal (fun i => (s₀ i:ℂ)) * r = 1 ∧ r*s = 1 := by
  dsimp only
  rw [Matrix.diagonal_conjTranspose,diagonal_mul_diagonal,diagonal_mul_diagonal,
    diagonal_mul_diagonal,← diagonal_one]
  constructor
  · congr 1
    funext i
    have hi : (√(s₀ i):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hp i)).ne'
    have hi' : (s₀ i:ℂ) = (√(s₀ i):ℂ)^2 := by
      exact_mod_cast (Real.sq_sqrt (hp i).le).symm
    simp only [Pi.star_apply,star_inv₀,Complex.star_def,Complex.conj_ofReal]
    field_simp
    exact hi'
  congr 1
  funext i
  exact inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr (hp i)).ne')

lemma rectangular_singular {m : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hp : (Aᴴ * A).PosDef) :
    ∃ (g : ℕ → ℝ), AntitoneOn g (Iio n) ∧
      ∃ (T : Matrix (Fin m) (Fin n) ℂ) (V : SquareMatrix n),
        Tᴴ * T = 1 ∧ Vᴴ * V = 1 ∧ A = T * stretches n g * V := by
  obtain ⟨U,s₀,hU,hs₀,hD,hp'⟩ := sorted_basis hp.isHermitian
  specialize hp' hp
  let g (i : ℕ) := if hi : i < n then Real.log (√(s₀ ⟨i,hi⟩)) else 0
  let r : SquareMatrix n := diagonal fun i => ((√(s₀ i))⁻¹ : ℂ)
  have hs : stretches n g = diagonal (fun i => (√(s₀ i) : ℂ)) := by
    unfold stretches
    congr 1
    funext i
    simp [g,Real.exp_log (Real.sqrt_pos.mpr (hp' i))]
  have hh := reciprocal hp'
  refine ⟨g,?_,A*U*r,Uᴴ,?_,?_,?_⟩
  · intro i hi j hj hij
    simp only [g,dite_eq_left (mem_Iio.mp hi),dite_eq_left (mem_Iio.mp hj)]
    exact Real.log_le_log (Real.sqrt_pos.mpr (hp' _)) (Real.sqrt_le_sqrt (hs₀ hij))
  · rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
    have he : (Uᴴ * Aᴴ) * (A*U) = diagonal (fun i => (s₀ i:ℂ)) := by
      simpa only [Matrix.mul_assoc] using hD
    rw [← Matrix.mul_assoc _ (A*U), Matrix.mul_assoc rᴴ,he]
    exact hh.1
  · rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hU
  rw [hs,Matrix.mul_assoc _ r,hh.2,Matrix.mul_one,Matrix.mul_assoc,mul_eq_one_comm.mp hU,
    Matrix.mul_one]

lemma singular_of_invertible (h : A.det ≠ 0) : ∃ g, Singular A g := by
  have hp : (Aᴴ * A).PosDef := (Matrix.posSemidef_conjTranspose_mul_self A).posDef_iff_det_ne_zero.mpr
    (by simp [Matrix.det_mul,Matrix.det_conjTranspose,h])
  obtain ⟨g,hg,hf⟩ := rectangular_singular hp
  exact ⟨g,hg,hf⟩

end Kpz.Profile.UniformColour.Certificate.Angular

module

public import Kpz.Profile.WaveUniformCompression

/-!
# Principal blocks and the logarithms of singular values

A compression to an orthonormal frame is a contraction on each
side of the diagonal matrix of singular values. Equality in the
volume bound holds on the leading pair of singular frames.
-/

@[expose] public section

noncomputable section

open Matrix Real Set
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular

abbrev SquareMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {k n : ℕ} {g : ℕ → ℝ} {A : SquareMatrix n}

lemma isometry_norm {T : Matrix (Fin n) (Fin k) ℂ} (ht : Tᴴ * T = 1) : ‖T‖ ≤ 1 := by
  cases isEmpty_or_nonempty (Fin k) with
  | inl hi => simp [show T = 0 from Subsingleton.elim _ _]
  | inr hi =>
    have hn := Matrix.l2_opNorm_conjTranspose_mul_self T
    rw [ht,norm_one] at hn
    nlinarith only [hn]

lemma product_isometry {U : SquareMatrix n} {V : Matrix (Fin n) (Fin k) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : (U*V)ᴴ * (U*V) = 1 := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,hU,Matrix.mul_one,hV]

lemma reciprocal_stretches (n : ℕ) (g : ℕ → ℝ) :
    stretches n g * stretches n (fun i => -g i) = 1 := by
  rw [stretches,stretches,diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  funext j
  rw [← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]

lemma unitary_det (ha : Aᴴ * A = 1) : ‖A.det‖ = 1 := by
  have h := congrArg (fun X : SquareMatrix n => ‖X.det‖) ha
  simp only [Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_star,det_one,norm_one] at h
  nlinarith only [h, norm_nonneg A.det]

def frame (hk : k ≤ n) : Matrix (Fin n) (Fin k) ℂ :=
  (1 : SquareMatrix n).submatrix id (Fin.castLE hk)

lemma frame_iso (hk : k ≤ n) : (frame hk)ᴴ * frame hk = 1 := by
  rw [frame,conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.conjTranspose_one,Matrix.one_mul,submatrix_one _ (Fin.castLE_injective hk)]

lemma frame_norm (hk : k ≤ n) : ‖frame hk‖ ≤ 1 := isometry_norm (frame_iso hk)

def principal (hk : k ≤ n) (A : SquareMatrix n) : SquareMatrix k :=
  A.submatrix (Fin.castLE hk) (Fin.castLE hk)

lemma principal_eq (hk : k ≤ n) (A : SquareMatrix n) :
    principal hk A = (frame hk)ᴴ * A * frame hk := by
  rw [frame,conjTranspose_submatrix,conjTranspose_one]
  rw [show (1 : SquareMatrix n).submatrix (Fin.castLE hk) id * A =
      A.submatrix (Fin.castLE hk) id from by
        simpa only [Matrix.one_mul,submatrix_id_id] using
          (Matrix.submatrix_mul (1 : SquareMatrix n) A
            (Fin.castLE hk) id id Function.bijective_id).symm]
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,Matrix.mul_one]
  rfl

lemma principal_one (hk : k ≤ n) : principal hk 1 = 1 :=
  Matrix.submatrix_one _ (Fin.castLE_injective hk)

lemma principal_contract (hk : k ≤ n) (ha : ‖A‖ ≤ 1) : ‖(principal hk A).det‖ ≤ 1 := by
  rw [principal_eq]
  have hf := frame_norm hk
  have hft : ‖(frame hk)ᴴ‖ ≤ 1 := (Matrix.l2_opNorm_conjTranspose _).trans_le hf
  exact det_contraction (contraction_mul (contraction_mul hft ha) hf)

lemma principal_stretches (hk : k ≤ n) (g : ℕ → ℝ) :
    principal hk (stretches n g) = stretches k g := by
  ext i j
  simp [principal,stretches,diagonal_apply,(Fin.castLE_injective hk).eq_iff]

lemma stretches_det (n : ℕ) (g : ℕ → ℝ) :
    ‖(stretches n g).det‖ = exp (∑ i ∈ Finset.range n, g i) := by
  rw [stretches,det_diagonal,norm_prod,← Fin.sum_univ_eq_sum_range,Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real,Real.norm_of_nonneg
    (Real.exp_pos _).le]

/-- A singular decomposition, ordered by decreasing logarithms. -/
structure Singular (A : SquareMatrix n) (g : ℕ → ℝ) : Prop where
  sorted : AntitoneOn g (Iio n)
  factors : ∃ U V : SquareMatrix n, Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
    A = U * stretches n g * V

lemma Singular.contract (ha : Singular A g) (hk : k ≤ n)
    {L : Matrix (Fin k) (Fin n) ℂ} {M : Matrix (Fin n) (Fin k) ℂ}
    (hl : ‖L‖ ≤ 1) (hm : ‖M‖ ≤ 1) :
    ‖(L * A * M).det‖ ≤ exp (∑ i ∈ Finset.range k, g i) := by
  obtain ⟨U,V,hU,hV,rfl⟩ := ha.factors
  simpa only [Matrix.mul_assoc] using compression
    (contraction_mul hl (isometry_norm hU)) (contraction_mul (isometry_norm hV) hm) ha.sorted hk

lemma Singular.principal_det (ha : Singular A g) (hk : k ≤ n) :
    ‖(principal hk A).det‖ ≤ exp (∑ i ∈ Finset.range k, g i) := by
  rw [principal_eq]
  exact ha.contract hk ((Matrix.l2_opNorm_conjTranspose _).trans_le (frame_norm hk))
    (frame_norm hk)

lemma Singular.total (ha : Singular A g) :
    ‖A.det‖ = exp (∑ i ∈ Finset.range n, g i) := by
  obtain ⟨U,V,hU,hV,rfl⟩ := ha.factors
  rw [det_mul,det_mul,norm_mul,norm_mul,unitary_det hU,unitary_det hV,
    stretches_det,mul_one,one_mul]

lemma Singular.attained (ha : Singular A g) (hk : k ≤ n) :
    ∃ (L : Matrix (Fin k) (Fin n) ℂ) (M : Matrix (Fin n) (Fin k) ℂ),
      ‖L‖ ≤ 1 ∧ ‖M‖ ≤ 1 ∧ ‖(L * A * M).det‖ = exp (∑ i ∈ Finset.range k, g i) := by
  obtain ⟨U,V,hU,hV,rfl⟩ := ha.factors
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hf := frame_norm hk
  refine ⟨(frame hk)ᴴ * Uᴴ,Vᴴ * frame hk,?_,?_,?_⟩
  · rw [← Matrix.conjTranspose_mul,Matrix.l2_opNorm_conjTranspose]
    exact contraction_mul (isometry_norm hU) hf
  · exact contraction_mul ((Matrix.l2_opNorm_conjTranspose _).trans_le (isometry_norm hV)) hf
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ Uᴴ U,hU,Matrix.mul_one,
    Matrix.mul_assoc _ V Vᴴ,hV',Matrix.mul_one,← principal_eq,
    principal_stretches,stretches_det]

end Kpz.Profile.UniformColour.Certificate.Angular

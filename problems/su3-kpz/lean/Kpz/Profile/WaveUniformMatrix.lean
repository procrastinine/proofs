module

public import Kpz.Profile.WaveUniformHolomorphic

/-!
# From matrix growth on an arc to sums of eigenvalues

The leading eigenvectors of the Hermitian derivative determine a
compression at every rank. Its determinant is a scalar holomorphic
minor, and the largest possible volume on the arc is the product
of the leading singular values there.
-/

@[expose] public section

noncomputable section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {k n : ℕ} {W : ℂ → SquareMatrix n} {B : SquareMatrix n} {R : ℝ}

lemma eigen_frame (h : B.IsHermitian) (hk : k ≤ n) :
    ∃ T : Matrix (Fin n) (Fin k) ℂ, Tᴴ * T = 1 ∧
      trace (Tᴴ * B * T) = ((∑ i ∈ Finset.range k, eigen B i : ℝ) : ℂ) := by
  obtain ⟨_,U,hU,he⟩ := eigen_basis h
  refine ⟨U * frame hk,?_,?_⟩
  · exact product_isometry hU (frame_iso hk)
  have hd : principal hk (Uᴴ * B * U) = diagonal (fun i => (eigen B i.val:ℂ)) := by
    rw [he]
    ext i j
    simp [principal,diagonal_apply,(Fin.castLE_injective hk).eq_iff]
  rw [← Fin.sum_univ_eq_sum_range,Complex.ofReal_sum,← trace_diagonal,← hd,principal_eq,
    conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma eigen_sum (h : B.IsHermitian) :
    ((∑ i ∈ Finset.range n, eigen B i : ℝ) : ℂ) = trace B := by
  obtain ⟨_,U,hU,he⟩ := eigen_basis h
  rw [← Fin.sum_univ_eq_sum_range,Complex.ofReal_sum,← trace_diagonal,← he,
    trace_mul_cycle,mul_eq_one_comm.mp hU,Matrix.one_mul]

lemma Holomorphic.singular (h : Holomorphic W B R) {θ : ℝ} (ht : θ ∈ Icc (0:ℝ) π) :
    Singular (W (Arc.arc θ)) (logarithms (W (Arc.arc θ))) :=
  canonical (by rw [h.determinant _ (Arc.lower_arc ht)]; exact one_ne_zero)

lemma Holomorphic.minor (h : Holomorphic W B R) (hr : 0 < R) (hk : k ≤ n) :
    ∃ F : ℂ → ℂ, Arc.Minor F (R * ∑ i ∈ Finset.range k, eigen B i) ∧
      ∀ θ ∈ Icc (0:ℝ) π, ‖F (Arc.arc θ)‖ ≤
        exp (∑ i ∈ Finset.range k, logarithms (W (Arc.arc θ)) i) := by
  obtain ⟨T,hT,hB⟩ := eigen_frame (h.hermitian hr) hk
  have hn := isometry_norm hT
  have hn' : ‖Tᴴ‖ ≤ 1 := (Matrix.l2_opNorm_conjTranspose _).trans_le hn
  refine ⟨fun z => (Tᴴ * W z * T).det,⟨h.block_smooth T,?_,?_,?_⟩,?_⟩
  · rw [h.centre,Matrix.mul_one,hT,det_one]
  · rw [Complex.ofReal_mul,← mul_assoc,← hB]
    exact h.block_trace hT
  · intro t ht
    exact det_contraction (contraction_mul (contraction_mul hn'
      (isometry_norm (h.diameter t ht))) hn)
  intro θ ht
  exact (h.singular ht).contract hk hn' hn

theorem Holomorphic.data (h : Holomorphic W B R) (hr : 0 < R) :
    RankData n R (eigen B) (fun θ => logarithms (W (Arc.arc θ))) := by
  have hh := h.hermitian hr
  refine ⟨(eigen_basis hh).1,fun θ ht => (h.singular ht).sorted,?_,?_,?_,
    fun k hk => h.minor hr hk.le⟩
  · apply Complex.ofReal_eq_zero.mp
    rw [eigen_sum hh,h.traceless hr]
  · intro θ ht
    apply Real.exp_eq_exp.mp
    rw [← (h.singular ht).total,h.determinant _ (Arc.lower_arc ht),norm_one,Real.exp_zero]
  intro i hi
  exact logarithms_continuousOn h.on_arc (fun θ ht => by
    rw [h.determinant _ (Arc.lower_arc ht)]; exact one_ne_zero) hi

theorem Holomorphic.majorant (h : Holomorphic W B R) (hr : 0 < R) :
    RankMajorant n R (eigen B) (fun θ => logarithms (W (Arc.arc θ))) :=
  (h.data hr).majorant hr

end Kpz.Profile.UniformColour.Certificate.Angular

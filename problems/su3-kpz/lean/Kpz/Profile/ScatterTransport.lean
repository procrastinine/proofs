import Kpz.Profile.ScatterInvariant

/-!
# Moving nearby projections by a small unitary

The map QP + (1-Q)(1-P) intertwines P and Q. It is invertible when
the projections have Hilbert–Schmidt distance less than one. Its polar
part is then an exact rotation with a linear distance bound. In
particular the rank need never be inferred from the probability law.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Kpz.Profile.Scatter

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

lemma pos_norm_le_trace {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    ‖A‖ ≤ (trace A).re := by
  have hn : ∀ i, 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg
  have ht : (trace A).re = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  rw [ht]
  conv_lhs => rw [hA.isHermitian.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hn i)).mpr
  intro i
  simpa [Real.norm_of_nonneg (hn i)] using
    Finset.single_le_sum (f := hA.isHermitian.eigenvalues) (fun i _ => hn i) (Finset.mem_univ i)

lemma operator_le_hn (A : Matrix d d ℂ) : ‖A‖ ≤ hn A := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (hn_nonneg _) two_ne_zero).mp
  rw [sq, ← l2_opNorm_conjTranspose_mul_self, hn_sq]
  exact pos_norm_le_trace (posSemidef_conjTranspose_mul_self _)

lemma polar_trace {U G : Matrix d d ℂ} (hU : Uᴴ * U = 1)
    (hs : (Uᴴ * G).PosSemidef) : (trace G).re ≤ (trace (Uᴴ * G)).re := by
  let S := Uᴴ * G
  have he : U * S = G := by
    rw [show S = Uᴴ * G from rfl, ← Matrix.mul_assoc, mul_eq_one_comm.mp hU, Matrix.one_mul]
  have he' : S * Uᴴ = Gᴴ := by
    rw [← he, conjTranspose_mul, show Sᴴ = S from hs.isHermitian]
  have ht : trace (U * S * Uᴴ) = trace S := by rw [trace_mul_cycle, hU, Matrix.one_mul]
  have hc : (trace Gᴴ).re = (trace G).re := by rw [trace_conjTranspose]; rfl
  have hn : 0 ≤ (trace ((1 - U) * S * (1 - U)ᴴ)).re :=
    (Complex.nonneg_iff.mp (hs.mul_mul_conjTranspose_same (1 - U)).trace_nonneg).1
  rw [conjTranspose_sub, conjTranspose_one, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    Matrix.one_mul, Matrix.sub_mul, trace_sub, trace_sub, trace_sub, ht, he, he',
    Complex.sub_re, Complex.sub_re, Complex.sub_re, hc] at hn
  change (trace G).re ≤ (trace S).re
  linarith

lemma polar_nearest {U G : Matrix d d ℂ} (hU : Uᴴ * U = 1)
    (hs : (Uᴴ * G).PosSemidef) : hn (G - U) ≤ hn (G - 1) := by
  apply (pow_le_pow_iff_left₀ (hn_nonneg _) (hn_nonneg _) two_ne_zero).mp
  have hu : hn U ^ 2 = hn (1 : Matrix d d ℂ) ^ 2 := by
    rw [hn_sq, hn_sq, hU, Matrix.mul_one, conjTranspose_one]
  rw [hn_sub_sq, hn_sub_sq, hu, conjTranspose_one, Matrix.one_mul]
  linarith [polar_trace hU hs]

private def link (P Q : Plane d) := Q.val * P.val + (1 - Q.val) * (1 - P.val)

private lemma link_intertwine (P Q : Plane d) : link P Q * P.val = Q.val * link P Q := by
  simp only [link, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
    P.property.isIdempotentElem.eq, Matrix.sub_mul, Matrix.one_mul, sub_self, Matrix.mul_zero,
    add_zero]
  rw [← Matrix.mul_assoc, Q.property.isIdempotentElem.eq, Matrix.mul_sub,
    ← Matrix.mul_assoc Q.val Q.val, Q.property.isIdempotentElem.eq, sub_self, add_zero]

private lemma link_gram (P Q : Plane d) : Commute ((link P Q)ᴴ * link P Q) P.val := by
  have he := congrArg Matrix.conjTranspose (link_intertwine P Q)
  rw [conjTranspose_mul, conjTranspose_mul, show P.valᴴ = P.val from P.property.isSelfAdjoint,
    show Q.valᴴ = Q.val from Q.property.isSelfAdjoint] at he
  show _ * _ = _ * _
  rw [Matrix.mul_assoc, link_intertwine, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc]

private lemma link_distance (P Q : Plane d) : hn (link P Q - 1) = hn (P.val - Q.val) := by
  let W := P.val - (1 - P.val)
  have hw : W * Wᴴ = 1 := by
    simp only [W, conjTranspose_sub, conjTranspose_one,
      show P.valᴴ = P.val from P.property.isSelfAdjoint, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, P.property.isIdempotentElem.eq]
    abel
  have he : link P Q - 1 = (Q.val - P.val) * W := by
    simp only [link, W, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      P.property.isIdempotentElem.eq]
    abel
  rw [he, hn_mul_unitary_right hw, ← hn_neg, neg_sub]

/-- The rotating unitary is close to the identity in operator norm. -/
theorem transport (P Q : Plane d) (h : hn (P.val - Q.val) < 1) :
    ∃ u : unitaryGroup d ℂ, rotatePlane u P = Q ∧ dist u 1 ≤ 2 * hn (P.val - Q.val) := by
  have hl : IsUnit (link P Q) := by
    have hh : ‖1 - link P Q‖ < 1 := by
      rw [norm_sub_rev]
      exact (operator_le_hn _).trans_lt ((link_distance P Q).trans_lt h)
    simpa using isUnit_one_sub_of_norm_lt_one hh
  obtain ⟨U, hU, hs, hu⟩ := polar_conjugates hl
  let u : unitaryGroup d ℂ := ⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU⟩
  refine ⟨u, Subtype.ext ?_, ?_⟩
  · change U * P.val * Uᴴ = Q.val
    rw [hu _ (link_gram P Q), link_intertwine, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hl), Matrix.mul_one]
  · change dist U (1 : Matrix d d ℂ) ≤ _
    rw [dist_eq_norm, ← link_distance P Q]
    refine (operator_le_hn _).trans ?_
    have he : U - 1 = -(link P Q - U) + (link P Q - 1) := by abel
    rw [he]
    exact (hn_add_le _ _).trans (by rw [hn_neg, two_mul]; exact add_le_add (polar_nearest hU hs) le_rfl)

end Kpz.Profile.Scatter

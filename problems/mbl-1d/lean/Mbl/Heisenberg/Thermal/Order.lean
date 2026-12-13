module

public import Mbl.Heisenberg.Thermal.Pairing

/-!
# Order bounds on the changes of a thermal test

Normalizing a positive test by a scalar does not change the expectation.
We therefore keep its smallest eigenvalue at least one and follow only
an upper bound for its norm.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {Λ : Finset ℤ} {P A B C U V : Op Λ} {L M : ℝ}

structure Test (L : ℝ) (B : Op Λ) : Prop where
  lower : 1 ≤ B
  norm : ‖B‖ ≤ L

theorem Test.nonneg (h : Test L B) : 0 ≤ B := zero_le_one.trans h.lower
theorem Test.mass_pos (h : Test L B) (hP : P ≠ 0) : 0 < mass P B :=
  (Thermal.mass_pos hP).trans_le (mass_mono P h.lower)

theorem Test.one (h : 1 ≤ L) : Test L (1 : Op Λ) :=
  ⟨le_rfl,(norm_one (α := Op Λ)).le.trans h⟩

theorem InvertibleBound.upper (h : InvertibleBound M U) :
    U * star U ≤ (M^2) • (1 : Op Λ) := by
  have ht := CStarAlgebra.mul_star_le_algebraMap_norm_sq U
  rw [Algebra.algebraMap_eq_smul_one] at ht
  exact ht.trans (smul_le_smul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h.norm 2)
    zero_le_one)

theorem InvertibleBound.lower (h : InvertibleBound M U) (hM : 0 < M) :
    (M^2)⁻¹ • (1 : Op Λ) ≤ U * star U := by
  obtain ⟨V,hv,hv'⟩ := h.inverse
  have hUV := mul_eq_one_comm.mp hv
  have hc : InvertibleBound M V := ⟨hv',U,hUV,h.norm⟩
  have he := star_right_conjugate_le_conjugate hc.upper U
  rw [← mul_assoc,hUV,one_mul,← star_mul,hUV,star_one,
    mul_smul_comm,mul_one,smul_mul_assoc] at he
  have hs := smul_le_smul_of_nonneg_left he (inv_nonneg.mpr (sq_nonneg M))
  rwa [inv_smul_smul₀ (by positivity : M^2 ≠ 0)] at hs

theorem Test.conj (h : Test L B) (hU : InvertibleBound M U) (hM : 1 ≤ M)
    (hc : Commute U B) :
    (M^2)⁻¹ • B ≤ U * B * star U ∧ U * B * star U ≤ M^2 • B := by
  have h₁ : Commute (star U) B := by
    rw [Commute,SemiconjBy]
    simpa only [star_mul, (IsSelfAdjoint.of_nonneg h.nonneg).star_eq] using
      congrArg star hc.eq.symm
  have h₂ := hc.mul_left h₁
  have h₃ (r : ℝ) : Commute (r • (1:Op Λ)) B := (Commute.one_left _).smul_left r
  rw [mul_assoc, h₁.symm.eq, ← mul_assoc]
  constructor
  · have hm := Commute.mul_nonneg
      (sub_nonneg.mpr (hU.lower (zero_lt_one.trans_le hM))) h.nonneg (h₂.sub_left (h₃ _))
    rwa [sub_mul,smul_mul_assoc,one_mul,sub_nonneg] at hm
  · have hm := Commute.mul_nonneg
      (sub_nonneg.mpr hU.upper) h.nonneg ((h₃ _).sub_left h₂)
    rwa [sub_mul,smul_mul_assoc,one_mul,sub_nonneg] at hm

theorem Test.approx (h : Test L B) (hU : InvertibleBound M U) (hV : InvertibleBound M V)
    (hM : 1 ≤ M) (hc : Commute U B)
    {ε : ℝ} (he : ‖V-U‖ ≤ M*ε)
    (hP : P ≠ 0) (hA : ‖A‖ ≤ 1) :
    |probe P A (U * B * star U) - probe P A (V * B * star V)| ≤ 4 * M^4 * L * ε := by
  have hm := zero_lt_one.trans_le hM
  have hl := (norm_nonneg _).trans h.norm
  have hn : ‖U*B*star U - V*B*star V‖ ≤ 2 * M^2 * L * ε := by
    rw [norm_sub_rev, show V*B*star V-U*B*star U =
      (V-U)*B*star V+ U*B*star (V-U) by rw [star_sub]; noncomm_ring]
    have hv := norm_mul_le ((V-U)*B) (star V)
    have hu := norm_mul_le (U*B) (star (V-U))
    rw [norm_star] at hv hu
    have hd := (norm_nonneg _).trans he
    exact (norm_add_le _ _).trans ((add_le_add
      (hv.trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul he h.norm (norm_nonneg _) hd)) hV.norm (norm_nonneg _) (mul_nonneg hd hl)))
      (hu.trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hU.norm h.norm (norm_nonneg _) hm.le)) he (norm_nonneg _)
        (mul_nonneg hm.le hl)))).trans_eq (by ring))
  have hmass := (mass_mono P
    ((smul_le_smul_of_nonneg_left h.lower (inv_nonneg.mpr (sq_nonneg M))).trans
      (h.conj hU hM hc).1))
  rw [map_smul,smul_eq_mul] at hmass
  have hi := Thermal.mass_pos hP
  have hdist := probe_distance P hA (star_right_conjugate_nonneg h.nonneg U)
    (star_right_conjugate_nonneg h.nonneg V)
  apply le_of_mul_le_mul_right _ (mul_pos (inv_pos.mpr (sq_pos_of_pos hm)) hi)
  refine (mul_le_mul_of_nonneg_left hmass (abs_nonneg _)).trans (hdist.trans ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2))
    hi.le).trans_eq ?_
  field_simp
  ring

end Mbl.Heisenberg.Thermal

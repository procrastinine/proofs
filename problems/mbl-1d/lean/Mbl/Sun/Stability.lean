module

public import Mbl.Memory.Plateau
public import Mbl.Memory.Sign
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Normalized stability of finite-volume correlations

The perturbation is measured in normalized Hilbert–Schmidt norm, so
a mean square assumption suffices even as the dimension grows.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Complex Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H K Z U V : Matrix ι ι ℂ}

/-- Represent the perturbation in two spectral bases at once. -/
lemma hsSq_two_bases (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hV : V ∈ unitary (Matrix ι ι ℂ)) {f g : ι → ℂ}
    (hf : coords U H = diagonal f) (hg : coords V K = diagonal g) :
    hsSq (H - K) =
      (∑ i, ∑ j, normSq (f i - g j) * normSq ((star U * V) i j)) /
        (Fintype.card ι : ℝ) := by
  have eq : star U * (H - K) * V =
      diagonal f * (star U * V) - (star U * V) * diagonal g := by
    rw [← hf, ← hg, coords, coords, mul_sub, sub_mul,
      Matrix.mul_assoc (star U * H), ← Matrix.mul_assoc U,
      (Unitary.mem_iff.mp hU).2, one_mul, Matrix.mul_assoc (star U) V,
      ← Matrix.mul_assoc V, ← Matrix.mul_assoc V, (Unitary.mem_iff.mp hV).2, one_mul,
      Matrix.mul_assoc, Matrix.mul_assoc (star U) K]
  rw [← hsSq_unitary_mul (Unitary.star_mem hU), ← hsSq_mul_unitary hV, eq, hsSq_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm _ (g j),
    ← sub_mul, normSq_mul]

lemma phase_stability (x y t : ℝ) :
    normSq (Complex.exp (↑(t * x) * I) - Complex.exp (↑(t * y) * I)) ≤
      t^2 * normSq ((x : ℂ) - y) := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * (x-y))
  rw [show I * ↑(t * (x-y)) = ↑(t * x) * I - ↑(t * y) * I by push_cast; ring,
    Complex.exp_sub, div_sub_one (Complex.exp_ne_zero _), norm_div,
    Complex.norm_exp_ofReal_mul_I, div_one, Real.norm_eq_abs] at h
  rw [normSq_eq_norm_sq, ← Complex.ofReal_sub, normSq_ofReal, ← sq, ← mul_pow,
    ← sq_abs (t * (x-y))]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem propagator_hs (hH : H.IsHermitian) (hK : K.IsHermitian) (t : ℝ) :
    hsSq (propagator H t - propagator K t) ≤ t^2 * hsSq (H-K) := by
  have hU := hH.eigenvectorUnitary.property
  have hV := hK.eigenvectorUnitary.property
  have hp (A : Matrix ι ι ℂ) (ha : A.IsHermitian) :
      coords (ha.eigenvectorUnitary : Matrix ι ι ℂ) (propagator A t) =
      diagonal (fun i => Complex.exp (↑(t * ha.eigenvalues i) * I)) := by
    rw [coords_propagator ha.eigenvectorUnitary.property, coords_spectral ha, propagator_realDiag]
  rw [hsSq_two_bases hU hV (hp H hH) (hp K hK),
    hsSq_two_bases hU hV (coords_spectral hH) (coords_spectral hK), ← mul_div_assoc,
    Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (phase_stability _ _ _) (normSq_nonneg _)

omit [DecidableEq ι] in
lemma hsSq_star (X : Matrix ι ι ℂ) : hsSq (star X) = hsSq X := by
  rw [hsSq, star_star, trace_mul_comm, hsSq]

lemma conjugate_stability (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hV : V ∈ unitary (Matrix ι ι ℂ)) (hZ : Z ∈ unitary (Matrix ι ι ℂ)) :
    hsSq (U * Z * star U - V * Z * star V) ≤ 4 * hsSq (U-V) := by
  rw [show U * Z * star U - V * Z * star V =
    (U - V) * Z * star U - V * Z * star (V - U) by
      rw [star_sub, mul_sub, sub_mul, sub_mul]; abel]
  refine (hsSq_sub_le _ _).trans ?_
  rw [hsSq_mul_unitary (Unitary.star_mem hU), hsSq_mul_unitary hZ,
    hsSq_unitary_mul (Submonoid.mul_mem _ hV hZ), hsSq_star,
    show hsSq (V-U) = hsSq (U-V) by rw [← neg_sub, hsSq, star_neg, neg_mul_neg, hsSq]]
  apply le_of_eq
  ring

variable [Nonempty ι]

theorem corr_stability_sq (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hZ : Z.IsHermitian) (hZZ : Z * Z = 1) (t : ℝ) :
    (corr H Z t - corr K Z t)^2 ≤ 4 * (t^2 * hsSq (H-K)) := by
  let D := orbit H Z t - orbit K Z t
  have hd : tracePair D Z = corr H Z t - corr K Z t := by
    have h : D.IsHermitian := (orbit_hermitian H hZ t).sub (orbit_hermitian K hZ t)
    rw [tracePair, h.isSelfAdjoint.star_eq]
    simp only [D, sub_mul, trace_sub, Complex.sub_re, sub_div, corr]
  have h := hsSq_nonneg (D - tracePair D Z • Z)
  rw [hsSq_sub_smul, hsSq_sign hZ hZZ, hd] at h
  refine (show _ ≤ hsSq D by nlinarith).trans ?_
  exact (conjugate_stability (propagator_unitary hH.isSelfAdjoint t)
    (propagator_unitary hK.isSelfAdjoint t) (unitary_of_sign hZ hZZ)).trans
      (mul_le_mul_of_nonneg_left (propagator_hs hH hK t) (by norm_num))

theorem corr_stability (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hZ : Z.IsHermitian) (hZZ : Z * Z = 1) (t : ℝ) :
    dist (corr H Z t) (corr K Z t) ≤ 2 * |t| * Real.sqrt (hsSq (H-K)) := by
  rw [Real.dist_eq]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt (hsSq_nonneg _)]
  exact (corr_stability_sq hH hK hZ hZZ t).trans_eq (by ring)

end Mbl.Sun

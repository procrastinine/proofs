module

public import Mbl.LateTime.Transitions

/-!
# Operator bounds for averages of a finite window

The scalar transition estimate holds for every unit input. Passing
to the operator norm of the time average costs no factor of the
dimension. The evolved contraction need not be Hermitian.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory Probability Probability.Packet

section Algebra

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {F : ℝ → R}

lemma mean_mul_right (hf : Continuous F) (A : R) (T : ℝ) :
    mean (fun t => F t * A) T = mean F T * A :=
  mean_map hf ((ContinuousLinearMap.mul ℝ R).flip A) T

lemma mean_mul_left (hf : Continuous F) (A : R) (T : ℝ) :
    mean (fun t => A * F t) T = A * mean F T :=
  mean_map hf (ContinuousLinearMap.mul ℝ R A) T

lemma mean_star [StarRing R] [StarModule ℝ R] [ContinuousStar R] (hf : Continuous F) (T : ℝ) :
    mean (fun t => star (F t)) T = star (mean F T) :=
  mean_map hf (starL' ℝ).toContinuousLinearMap T

end Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ℝ → Matrix ι ι ℂ}
    {A B U H : Matrix ι ι ℂ} {E : ι → ℝ} {δ T r : ℝ}

lemma mean_coords (hf : Continuous F) (U : Matrix ι ι ℂ) (T : ℝ) :
    mean (fun t => coords U (F t)) T = coords U (mean F T) := by
  simp only [coords]
  exact (mean_mul_right (F := fun t => star U * F t) (continuous_const.mul hf) U T).trans
    (by rw [mean_mul_left hf])

lemma mean_entry (hf : Continuous F) (i j : ι) (T : ℝ) :
    mean (fun t => F t i j) T = mean F T i j :=
  mean_map hf (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap T

lemma mean_hermitian (hf : Continuous F) (hs : ∀ t, (F t).IsHermitian) (T : ℝ) :
    (mean F T).IsHermitian := by
  change star (mean F T) = _
  rw [← mean_star hf]
  simp_rw [fun t => (hs t).star_eq]

lemma mean_elem (hf : Continuous F) (x y : ι → ℂ) (T : ℝ) :
    mean (fun t => elem x (F t) y) T = elem x (mean F T) y := by
  let L : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun A => elem x A y
      map_add' := fun A B => by rw [elem, add_mulVec, dotProduct_add]; rfl
      map_smul' := fun a A => by rw [elem, smul_mulVec, dotProduct_smul]; rfl }
  exact mean_map hf L.toContinuousLinearMap T

lemma norm_test (hA : A.IsHermitian) (hr : 0 ≤ r)
    (h : ∀ x, size x = 1 → ‖elem x A x‖ ≤ r) : ‖A‖ ≤ r := by
  rw [← coords_norm hA.eigenvectorUnitary.property A, coords_spectral hA,
    realDiag, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_
  have hh := h _ (size_unit (col_unit hA.eigenvectorUnitary.property i))
  rwa [col_elem, coords_spectral, realDiag, diagonal_apply_eq] at hh

lemma orbit_continuous (hH : H.IsHermitian) (A : Matrix ι ι ℂ) : Continuous (orbit H A) :=
  continuous_iff_continuousAt.mpr fun t => (mixedOrbit_hasDerivAt hH.isSelfAdjoint H A t).continuousAt

theorem operator_dephasing (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hδ : 0 < δ) (hT : 0 < T) (hpair : PairGap E δ)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hB : B.IsHermitian)
    (hx : ∀ i, coords U A i i = 0) (hy : ∀ i, coords U B i i = 0) :
    ‖mean (fun t => star (orbit H A t) * B * orbit H A t) T‖ ≤ 18 / (T*δ) := by
  let F := fun t => star (orbit H A t) * B * orbit H A t
  have ho := orbit_continuous (hermitian_of_levels hU hE) A
  have hc : Continuous F := (ho.star.mul continuous_const).mul ho
  have hs (t) : (F t).IsHermitian := by
    change star (F t) = _
    simp only [F, star_mul, star_star, hB.star_eq, Matrix.mul_assoc]
  rw [← coords_norm hU]
  refine norm_test (coords_hermitian U (mean_hermitian hc hs T)) (by positivity) fun x hu => ?_
  have hcont : Continuous (fun t => coords U (F t)) :=
    (continuous_const.mul hc).mul continuous_const
  rw [← mean_coords hc, ← mean_elem hcont]
  have heq (t) : elem x (coords U (F t)) x =
      elem (coords U (orbit H A t) *ᵥ x) (coords U B) (coords U (orbit H A t) *ᵥ x) := by
    simp only [F, coords_mul hU, coords_star, elem_coords]
    rfl
  simp_rw [heq]
  exact transition_average hU hE hδ hT hpair ha hb hx hy hu

end Mbl.LateTime

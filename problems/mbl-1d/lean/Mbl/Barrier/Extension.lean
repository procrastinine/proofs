module

public import Mbl.Barrier.Probability
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Functional calculus in an extended system

An operator on the larger system may commute with the Hamiltonian on a
prefix without commuting with the whole algebra on that prefix. By
resolving the identity on both sides we obtain the commutation relation
for every spectral function, also after any unital embedding.
-/

@[expose] public section
noncomputable section

namespace Mbl.Barrier

open Matrix Mbl.Probability Mbl.Probability.Packet Mbl.Memory Mbl.Grain
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Q T U : Matrix ι ι ℂ} {E : ι → ℝ} {w : ℝ} {x : ι → ℂ}

variable {D : Type*} [CStarAlgebra D]

def columnProj (U : Matrix ι ι ℂ) (i : ι) : Matrix ι ι ℂ :=
  dressed U (Pi.single i 1)

lemma sum_proj (hU : U ∈ unitary (Matrix ι ι ℂ)) : ∑ i, columnProj U i = 1 := by
  apply coords_injective hU
  rw [coords_one hU, show coords U (∑ i, columnProj U i) =
      ∑ i, coords U (columnProj U i) by simp only [coords, Finset.mul_sum, Finset.sum_mul]]
  simp only [columnProj, coords_dressed hU]
  ext i j
  by_cases h : i = j
  · subst j
    simp [realDiag, Matrix.sum_apply, Pi.single_apply, apply_ite Complex.ofReal]
  · simp [realDiag, Matrix.sum_apply, h]

lemma proj_left (hU : U ∈ unitary (Matrix ι ι ℂ)) (f : ι → ℝ) (i : ι) :
    columnProj U i * dressed U f = (f i : ℂ) • columnProj U i := by
  apply coords_injective hU
  rw [coords_mul hU, show coords U ((f i : ℂ) • columnProj U i) =
      (f i : ℂ) • coords U (columnProj U i) by
        simp only [coords, mul_smul_comm, smul_mul_assoc]]
  rw [columnProj, coords_dressed hU, coords_dressed hU, realDiag, realDiag,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

lemma proj_right (hU : U ∈ unitary (Matrix ι ι ℂ)) (f : ι → ℝ) (i : ι) :
    dressed U f * columnProj U i = (f i : ℂ) • columnProj U i := by
  rw [← proj_left hU]
  exact (dressed_commute hU f _).eq

lemma block_rule (φ : Matrix ι ι ℂ →⋆ₐ[ℂ] D) (hU : U ∈ unitary (Matrix ι ι ℂ))
    (f : ι → ℝ) (X : D) (i j : ι) :
    φ (columnProj U i) * (φ (dressed U f) * X - X * φ (dressed U f)) * φ (columnProj U j) =
      ((f i : ℂ) - (f j : ℂ)) • (φ (columnProj U i) * X * φ (columnProj U j)) := by
  rw [mul_sub, sub_mul, ← mul_assoc _ (φ (dressed U f)), ← map_mul, proj_left hU,
    map_smul, smul_mul_assoc, smul_mul_assoc, mul_assoc _ (X * _), mul_assoc X,
    ← map_mul, proj_right hU, map_smul, mul_smul_comm, mul_smul_comm, ← mul_assoc, sub_smul]

theorem spectral_commute (φ : Matrix ι ι ℂ →⋆ₐ[ℂ] D) (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hE : coords U H = realDiag E) {f : ι → ℝ}
    (hf : ∀ i j, E i = E j → f i = f j) {X : D} (hX : Commute (φ H) X) :
    Commute (φ (dressed U f)) X := by
  have hd : dressed U E = H := coords_injective hU ((coords_dressed hU E).trans hE.symm)
  have hb : ∀ i j, φ (columnProj U i) *
      (φ (dressed U f) * X - X * φ (dressed U f)) * φ (columnProj U j) = 0 := by
    intro i j
    rw [block_rule φ hU]
    by_cases h : E i = E j
    · rw [hf i j h, sub_self, zero_smul]
    · have hx := (block_rule φ hU E X i j).symm
      rw [hd, hX.eq, sub_self, mul_zero, zero_mul, smul_eq_zero] at hx
      rw [hx.resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne h)), smul_zero]
  have hm : ∑ i, φ (columnProj U i) = 1 := by rw [← map_sum, sum_proj hU, map_one]
  have hsum := Finset.sum_eq_zero (s := Finset.univ) (fun i _ =>
    Finset.sum_eq_zero (s := Finset.univ) (fun j _ => hb i j))
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hm, one_mul, mul_one] at hsum
  exact sub_eq_zero.mp hsum

end Mbl.Barrier

module

public import Mbl.Counting.Quasimode
public import Mbl.Counting.EigenstateCharge

/-!
# The largest Schmidt weight is bounded by a charge probability

A reduced state in a fixed sector is block diagonal in the left
charge. Its norm is bounded by the largest trace of one block. This
gives a test for the return probability using only the largest squared
Schmidt coefficients in a basis of approximate eigenstates.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory Mbl.Localization.Entanglement
open Mbl.Probability.Packet (size)
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

variable {L R I : Type*} [Fintype L] [DecidableEq L] [Nonempty L] [Fintype I]
    {P : I → Matrix L L ℂ} {ρ : Matrix L L ℂ} {m : I → ℝ}

private theorem norm_le_trace (hρ : ρ.PosSemidef) : ‖ρ‖ ≤ (trace ρ).re := by
  obtain ⟨X, hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [hx, star_eq_conjTranspose, l2_opNorm_conjTranspose_mul_self, ← sq, ← frobSq_eq]
  exact opNorm_le_frob X

/-- An upper bound on the trace of each charge block bounds the norm
of the whole state. The blocks need not be one-dimensional. -/
theorem norm_le_block_bound (hp : Projective P) (hρ : ρ.PosSemidef)
    (hc : ∀ j, Commute (P j) ρ) {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ j, (trace (P j * ρ)).re ≤ a) : ‖ρ‖ ≤ a := by
  have hj (j : I) : P j * ρ * P j = P j * ρ := by
    rw [mul_assoc, ← (hc j).eq, ← mul_assoc, hp.idempotent]
  have hd (j : I) : P j * ρ ≤ a • P j := by
    have h : (P j * ρ).PosSemidef := by
      simpa only [(hp.positive j).isHermitian.eq, hj] using
        hρ.conjTranspose_mul_mul_same (P j)
    have hm := (CStarAlgebra.norm_le_iff_le_algebraMap _ ha h.nonneg).mp
      ((norm_le_trace h).trans (hb j))
    have hh := star_left_conjugate_le_conjugate hm (P j)
    rw [(hp.positive j).isHermitian.isSelfAdjoint.star_eq, ← mul_assoc, hp.idempotent,
      hj, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
      hp.idempotent] at hh
    exact hh
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ ha hρ.nonneg, Algebra.algebraMap_eq_smul_one]
  have h := sum_le_sum (s := univ) fun j _ => hd j
  rwa [← Matrix.sum_mul, ← Finset.smul_sum, sum_projections hp, one_mul] at h

variable [Fintype R] [DecidableEq R]
    {H U : Matrix (L × R) (L × R) ℂ} {E : L × R → ℝ}
    {B : Matrix R R ℂ} {T η : ℝ}

theorem schmidt_bound [Nonempty I] (hp : Projective P) (hm : Function.Injective m)
    (hB : B.IsHermitian) {i : L × R} {q : ℝ}
    (hq : (charge P m ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix L L ℂ) ⊗ₖ B) *ᵥ U.col i =
        (q : ℂ) • U.col i) :
    ‖column U i‖ ^ 2 ≤
      univ.sup' univ_nonempty (sectorProb (fun j => P j ⊗ₖ (1 : Matrix R R ℂ)) U i) := by
  have hc := commute_sectors hp hm (charge_reduction (charge_hermitian hp m) hB hq)
  have he : ‖column U i * (column U i)ᴴ‖ = ‖column U i‖ ^ 2 := by
    simpa only [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, sq] using
      l2_opNorm_conjTranspose_mul_self (column U i)ᴴ
  rw [← he]
  refine norm_le_block_bound hp (posSemidef_self_mul_conjTranspose _) hc ?_ ?_
  · obtain ⟨j⟩ := ‹Nonempty I›
    exact (sectorProb_nonneg (projective_left hp) U i j).trans (le_sup' _ (mem_univ j))
  · intro j
    rw [← sectorProb_left]
    exact le_sup' _ (mem_univ j)

/-- For an orthonormal basis of quasimodes with definite total charge,
the mean largest squared Schmidt coefficient is at most the square root
of the return probability plus the residual error. -/
theorem quasimode_schmidt [Nonempty R] [Nonempty I]
    (hH : H.IsHermitian) (hp : Projective P) (hm : Function.Injective m)
    (hB : B.IsHermitian) (hU : U ∈ unitary (Matrix (L × R) (L × R) ℂ)) (hT : 0 < T)
    (hr : ∀ i, size (H *ᵥ U.col i - (E i : ℂ) • U.col i) ≤ η)
    (hq : ∀ i, ∃ q : ℝ, (charge P m ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix L L ℂ) ⊗ₖ B) *ᵥ
      U.col i = (q : ℂ) • U.col i) :
    (∑ i, ‖column U i‖ ^ 2) / (Fintype.card (L × R) : ℝ) ≤ η * T / 4 +
      Real.sqrt (triangular (returnProb (fun j => P j ⊗ₖ (1 : Matrix R R ℂ)) H) T) := by
  refine le_trans ?_ (quasimode_return hH (projective_left hp) hU hT hr)
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)
  obtain ⟨_,hi⟩ := hq i
  exact schmidt_bound hp hm hB hi

end Mbl.Counting

import Kpz.ThermalCurrent.VertexGrade
import Kpz.ThermalRegister.SpectralGate
import Kpz.ThermalCurrent.VertexGenerator

/-!
# From graded rational labels to the zero-rapidity clusters

A Casimir bound controls the scaled coupling uniformly on all
summands. The grade estimate on its eigenvalues and the edge
relations for rational labels then give the two inputs for the
polynomial and exponential approximations.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

open Kpz.ThermalRegister

variable {J : Type} [Fintype J] {S : PairSpectrum A V J}
    {g : J → ℕ} {root : J} {z : ℝ → J → ℂ} {σ B C : ℝ} {L : ℕ}

theorem abs_eigen (S : PairSpectrum A V J) (j : J) : |S.x j| ≤ ‖pairX A V‖ := by
  have he := norm_mul_le (pairX A V) (S.P j)
  rw [S.eig,norm_smul,Complex.norm_real,Real.norm_eq_abs] at he
  exact le_of_mul_le_mul_right he (norm_pos_iff.mpr (S.nonzero j))

variable [Nonempty α]

theorem pair_norm (A : Rep G α) (V : Rep G (Fin d)) :
    ‖pairX A V‖ ≤ Real.sqrt ((N:ℝ) * A.cT) * Turn.cost V := by
  rw [pairX,Turn.cost,Finset.mul_sum]
  refine norm_sum_le_of_le _ fun a _ => ?_
  have he : A.T a ⊗ₖ V.T a = auxHom α _ (A.T a) * siteHom α _ (V.T a) := by
    rw [auxHom_apply,siteHom_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [he]
  exact (norm_mul_le ..).trans (mul_le_mul ((norm_register _).trans (generator_bound A a))
    (norm_siteHom _ _) (norm_nonneg _) (Real.sqrt_nonneg _))

theorem GradeClusters.of_labels (h : S.Labels root z)
    (h₀ : g root = 0) (hg : ∀ ⦃i j⦄, S.graph.Adj i j → g i = g j + 1 ∨ g j = g i + 1)
    (hs : Fintype.card J ≤ L) (hσ : 0 < σ)
    (hC : Real.sqrt ((N:ℝ) * A.cT) ≤ C * σ)
    (hx : ∀ j, |S.x j - (S.x root - σ * g j)| ≤ B) :
    GradeClusters S g (spectralGate h 0) σ (max B (C * Turn.cost V)) L := by
  refine ⟨hs,fun j => ?_,⟨S.x root / σ,fun j => ?_⟩,spectral_zero h g h₀ hg⟩
  · refine le_trans ?_ (le_max_right ..)
    rw [abs_div,abs_of_pos hσ,div_le_iff₀ hσ]
    exact ((abs_eigen S j).trans (pair_norm A V)).trans
      ((mul_le_mul_of_nonneg_right hC (Turn.cost_nonneg V)).trans_eq (by ring))
  · rw [show S.x j / σ - (S.x root / σ - (g j:ℝ)) =
        (S.x j - (S.x root - σ * g j)) / σ by field_simp,abs_div,abs_of_pos hσ]
    exact div_le_div_of_nonneg_right ((hx j).trans (le_max_left ..)) hσ.le

end Sparse
end Kpz.ThermalCurrent

import Kpz.ThermalCurrent.VertexSpectrum

/-!
# Clusters of eigenvalues with a common parity

In a graded auxiliary family, the scaled eigenvalues lie within
order 1/σ of a shift of integer grades. The normalization by i makes
the gate skew-adjoint. No separation is required between eigenvalues
in the same grade.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {J : Type*} [Fintype J] {S : PairSpectrum A V J}
    {g : J → ℕ} {R : Gate α d} {σ B : ℝ} {L : ℕ}

structure GradeClusters (S : PairSpectrum A V J) (g : J → ℕ)
    (R : Gate α d) (σ B : ℝ) (L : ℕ) : Prop where
  size : Fintype.card J ≤ L
  bound : ∀ j, |S.x j / σ| ≤ B
  cluster : ∃ x₀ : ℝ, ∀ j, |S.x j / σ - (x₀ - (g j:ℝ))| ≤ B / σ
  parity : R.R = S.op (fun j => Complex.I * (-1:ℂ)^g j)

namespace GradeClusters

variable (h : GradeClusters S g R σ B L)
include h

theorem bound_pair (hB : 0 ≤ B) : ‖scaledPair A V σ‖ ≤ B := by
  rw [← spectral_scaled S σ]
  refine spectral_norm S hB fun j => ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact h.bound j

theorem valid : Turn.Valid R.R := by
  refine ⟨?_,R.unit_left⟩
  rw [h.parity,S.op_star]
  simp only [Complex.star_def,map_mul,Complex.conj_I,map_pow,map_neg,map_one,neg_mul,
    PairSpectrum.op,neg_smul,Finset.sum_neg_distrib]

theorem rotates : Rotates R A V := by
  intro a
  rw [h.parity]
  exact S.op_inv _ a

theorem grade_gap (hσ : 0 < σ) (hlarge : 4 * B ≤ σ) {j k : J} (hne : g j ≠ g k) :
    1/2 ≤ |S.x j / σ - S.x k / σ| := by
  obtain ⟨x₀,hx⟩ := h.cluster
  have h₁ := abs_le.mp (hx j)
  have h₂ := abs_le.mp (hx k)
  have hδ : B / σ ≤ 1/4 := (div_le_iff₀ hσ).mpr (by linarith)
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have hh : (g j:ℝ) + 1 ≤ g k := by exact_mod_cast hlt
    exact le_trans (by linarith only [h₁.1,h₂.2,hδ,hh]) (le_abs_self _)
  · have hh : (g k:ℝ) + 1 ≤ g j := by exact_mod_cast hgt
    exact le_trans (by linarith only [h₁.2,h₂.1,hδ,hh]) (neg_le_abs _)

end GradeClusters
end Sparse
end Kpz.ThermalCurrent

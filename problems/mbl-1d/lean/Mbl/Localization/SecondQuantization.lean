module

public import Mbl.Localization.CAR
public import Mbl.Localization.Correlator

/-!
# Diagonalizing a many-body Hamiltonian by rotating the modes

Given a real one-particle Hamiltonian and an orthonormal eigenbasis,
its number-conserving second quantization is the corresponding linear
combination of mode occupations. In particular all the signed
occupations are exactly conserved, even if the spectrum has degeneracies.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset

namespace CAR

variable {I B : Type*} [DecidableEq I] [Fintype I] [CStarAlgebra B]
    {H : Matrix I I ℝ} (F : CAR I B)

/-- Annihilation operator for a real wave function. -/
def wave (u : I → ℝ) : B := ∑ i, u i • F.c i

theorem wave_anti (u : I → ℝ) (j : I) :
    F.wave u * F.c j + F.c j * F.wave u = 0 := by
  simp only [wave, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_add_distrib, ← smul_add, F.anti, smul_zero, Finset.sum_const_zero]

theorem wave_mixed (u : I → ℝ) (j : I) :
    F.wave u * star (F.c j) + star (F.c j) * F.wave u = u j • (1 : B) := by
  simp only [wave, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_add_distrib, ← smul_add, F.mixed]
  simp [smul_ite]

/-- The transformed modes obey the same canonical relations. -/
def rotate (U : Modes H) : CAR I B where
  c a := F.wave (U.entry a)
  anti a b := by
    conv_lhs =>
      lhs
      rhs
      rw [wave]
    conv_lhs =>
      rhs
      lhs
      rw [wave]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_add_distrib, ← smul_add, F.wave_anti, smul_zero, Finset.sum_const_zero]
  mixed a b := by
    have hs : star (F.wave (U.entry b)) = ∑ j, U.entry b j • star (F.c j) := by
      simp only [wave, star_sum, star_smul, star_trivial]
    simp only [hs, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_add_distrib, ← smul_add, F.wave_mixed, smul_smul, ← Finset.sum_smul]
    rw [U.orthogonal]
    by_cases h : a = b <;> simp [h, Ne.symm]

/-- Inverse orthogonal transformation of the annihilation operators. -/
theorem inverse (U : Modes H) (i : I) :
    ∑ a, U.entry a i • (F.rotate U).c a = F.c i := by
  simp only [rotate, wave, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, U.complete]
  simp [ite_smul]

/-- The number-conserving many-body Hamiltonian of a real matrix. -/
def lift (H : Matrix I I ℝ) : B :=
  ∑ i, ∑ j, H i j • (star (F.c i) * F.c j)

theorem expand_row (U : Modes H) (i : I) :
    F.wave (H i) = ∑ a, (U.energy a * U.entry a i) • (F.rotate U).c a := by
  unfold wave
  conv_lhs =>
    enter [2, j]
    rw [← F.inverse U j]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul]
  have he := congrFun (U.eigen a) i
  change (∑ j, H i j * U.entry a j) = U.energy a * U.entry a i at he
  rw [he]

/-- Exact diagonalization by a sum of commuting projections. -/
theorem diagonalization (U : Modes H) :
    F.lift H = ∑ a, U.energy a • occupation ((F.rotate U).c a) := by
  calc
    _ = ∑ i, star (F.c i) * F.wave (H i) := by
      simp only [lift, wave, Finset.mul_sum, mul_smul_comm]
    _ = _ := by
      simp only [F.expand_row U, Finset.mul_sum, mul_smul_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hs : star ((F.rotate U).c a) = ∑ i, U.entry a i • star (F.c i) := by
        simp only [rotate, wave, star_sum, star_smul, star_trivial]
      simp only [occupation, hs, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_smul]

theorem lift_selfAdjoint (U : Modes H) : IsSelfAdjoint (F.lift H) := by
  rw [F.diagonalization U]
  simp only [IsSelfAdjoint, star_sum, star_smul, star_trivial, (occupation_selfAdjoint _).star_eq]

/-- Every rotated spin is an exact symmetry of the many-body Hamiltonian. -/
theorem conserved (U : Modes H) (a : I) :
    Commute (F.lift H) (charge ((F.rotate U).c a)) := by
  rw [F.diagonalization U]
  refine Commute.sum_left _ _ _ fun b _ => ?_
  have h := (F.rotate U).occupation_commute b a
  exact ((h.add_right h).sub_right (Commute.one_right _)).smul_left _

end CAR

end Mbl.Localization

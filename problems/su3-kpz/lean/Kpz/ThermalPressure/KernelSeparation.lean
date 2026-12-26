import Kpz.Profile.WaveLiftPhysical
import Kpz.Profile.WavePhysical
import Kpz.LaxFamily.Exists

/-!
# Distances between pairs of exterior registers

The registers of a rectangle at two different angles can be exchanged by a
unitary matrix. Conjugation by this matrix nearly maps the spin of the first
pair to the spin of the second. The error is at most the square of the
logarithm of the width. It is measured at infinite temperature, where the
error is the exact distance between two vectors, and it only involves the
registers.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Kpz.LaxFamily Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.CurrentBound Kpz.Setting
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Cut

variable {d : ℕ} [NeZero d]

/-- The error in the exchange of the spins of two pairs of registers. -/
def pairError (i : RowIndex d) (u x y : ℝ) (q : Matrix (Fin d) (Fin d) ℂ) :=
  let R := exteriorRectangle (row_height i) (i.2+1)
  normalizedHS (discrepancy (R.crossingUnitary (Nat.succ_pos _) (row_height_lt i) u u x y)
    (Braid.front _ (R.pairCharge q)) (Braid.back _ (R.pairCharge q)))

lemma pairError_smul (i : RowIndex d) (u x y : ℝ) (q : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) :
    pairError i u x y (z • q) = ‖z‖ * pairError i u x y q := by
  unfold pairError
  have h (R : RectangleModule (RectangleBasis (row_height i) (i.2+1)) d (i.1.val+1) (i.2+1)) :
      R.pairCharge (z • q) = z • R.pairCharge q := by
    simp only [pairCharge,map_smul,smul_add]
  dsimp only
  rw [h,map_smul,map_smul,discrepancy,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,hs_smul]
  rfl

theorem pair_separation {q : Matrix (Fin d) (Fin d) ℂ} (hq : q.IsHermitian) (ht : trace q = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : RowIndex d) (u t : ℝ), t ∈ Set.Ico (0:ℝ) 1 →
      pairError i u 0 t q ≤ K * Real.log (2*((i.2:ℝ)+1))^2 := by
  by_cases h₀ : q = 0
  · subst h₀
    refine ⟨0,le_rfl,fun i u t _ => ?_⟩
    have h := pairError_smul i u 0 t (0 : Matrix (Fin d) (Fin d) ℂ) 0
    rw [zero_smul,norm_zero,zero_mul] at h
    rw [h,zero_mul]
  by_cases hd : 2 ≤ d
  swap
  · refine ⟨0,le_rfl,fun i => ?_⟩
    have := i.1.isLt
    omega
  obtain ⟨S,hS,hP,-⟩ := permLaxFamilyExists d hd
  obtain ⟨κ,hκ,J,hJ⟩ := exists_physical hS hP hq h₀ ht
  obtain ⟨K,hK,h⟩ := (J.continuation hq ht).cut_separation hJ ht
  have hc : 0 < Real.sqrt (chi q) := Real.sqrt_pos.mpr (chi_pos hq h₀)
  refine ⟨Real.sqrt (chi q) * K,by positivity,fun i u t hi => ?_⟩
  have hd := (J.continuation hq ht).mixed_distance hJ ht i u u
    (show |(0:ℝ)| < 1 by simp) (show |t| < 1 by rw [abs_of_nonneg hi.1]; exact hi.2)
  have hb : pairError i u 0 t (normalizedProbe q) ≤ K * Real.log (2*((i.2:ℝ)+1))^2 :=
    hd.symm.trans_le (h i u t hi)
  have he : ‖((Real.sqrt (chi q):ℂ)⁻¹)‖ = (Real.sqrt (chi q))⁻¹ := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
  rw [normalizedProbe,pairError_smul,he,inv_mul_le_iff₀ hc] at hb
  rw [mul_assoc]
  exact hb

end Kpz.Profile.Cut

import Kpz.ModeExclusion.ScalarBlock
import Kpz.Profile.ScatterCompression

/-!
# The microscopic scalar witness

For `M` disjoint spin blocks of length `N²`, choose the auxiliary width
`2N−a`, so the row denominator at zero rapidity is exactly `N²`.
The pairing and the norm of the two normalized pulses are independent
of `M`. This permits the use of that witness at any observation length.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical
open Kpz.Profile.Cut.Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)


/-- Average of the centered squares at the physical spacing. -/
def probe (q : Matrix (Fin d) (Fin d) ℂ) (N M : ℕ) : Hs d :=
  ((Real.sqrt M:ℂ)⁻¹) • ∑ j ∈ range M, wick q (↑(j*N^2):ℤ) (N^2)

/-- Scalar charge on the same interval. -/
def witness (N M : ℕ) : Hs d :=
  ((Real.sqrt M:ℂ)⁻¹) • mark hS (exteriorRectangle ha.le (2*N-a)) ha₁ ha 0 (M*N^2)

lemma width_exact {a N : ℕ} (h : a ≤ 2*N) :
    rowDenom a (2*N-a) 0 = (N:ℝ)^2 := by
  unfold rowDenom RectangleModule.halfWidth
  rw [Nat.cast_sub h]
  push_cast
  ring

lemma witness_norm {N M : ℕ} (h : a < 2*N) (hM : 1 ≤ M) :
    ‖witness hS ha₁ ha N M‖^2 =
      (((d:ℝ)^2 - 1) / (4*d^2)) * (rowVariance d a (2*N-a)/N^2) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  rw [witness,norm_smul,mul_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,
      Real.sq_sqrt (by positivity),mark_norm,width_exact h.le]
  push_cast
  field_simp

lemma probe_witness (hh : qᴴ = q) (ht : trace q = 0) {N M : ℕ} (h : a < 2*N) (hM : 1 ≤ M) :
    ⟪probe q N M,witness hS ha₁ ha N M⟫_ℂ =
      (((chi q / d) * (rowVariance d a (2*N-a)/N^2) * (1-1/(N:ℝ)^2)^(N^2):ℝ):ℂ) := by
  let γ := rowVariance d a (2*N-a)
  let A := mark hS (exteriorRectangle ha.le (2*N-a)) ha₁ ha 0 (M*N^2)
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have he (j : ℕ) (hj : j ∈ range M) :
      ⟪wick q (↑(j*N^2):ℤ) (N^2),A⟫_ℂ =
        (((chi q / d) * (γ/N^2) * (1-1/(N:ℝ)^2)^(N^2):ℝ):ℂ) := by
    have hm : j*N^2 + N^2 ≤ M*N^2 := by
      rw [←Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (mem_range.mp hj)
    dsimp only [A,γ]
    rw [wick_mark hS _ ha₁ ha (by omega) hh ht 0 hm,width_exact h.le]
    congr 1
    push_cast
    field_simp
    ring
  rw [probe,witness,inner_smul_left,inner_smul_right,sum_inner,sum_congr rfl he,
      sum_const,card_range,nsmul_eq_mul,map_inv₀,Complex.conj_ofReal,←mul_assoc,←mul_inv,
      ←sq,←Complex.ofReal_pow,Real.sq_sqrt hM'.le,Complex.ofReal_natCast,inv_mul_cancel_left₀
        (Nat.cast_ne_zero.mpr (show M ≠ 0 by omega))]

end Kpz.ModeExclusion.Microscopic

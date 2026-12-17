import Kpz.ThermalRegister.CurrentDenominator

/-!
# The spin component of the renewal equation

Summing the single-block expansion after the phase has been
inserted keeps the full quadratic coefficient of the spin.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d₀ d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d₀)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}
open Kpz.Profile (normalizedHS normalizedHS_nonneg)
open Kpz.ThermalCurrent.Quadratic
variable {s : ℕ} {h₀ u : ℝ} {W : Obs d n} {P : Quadratic V α s h₀} {F : P.Register d u}
    {Q ρ : Mat α} {L : Law} {z : ℂ}


private lemma scalar_residual {H : Type} [AddCommGroup H] [Module ℂ H]
    (X Y : H) (a b w z r : ℂ) (hr : r ≠ 0) :
    r^2 • (w • X - w • z • Y) -
      (w * (r^2 * (1-z) + z * (a/2 * b))) • X =
    w • z • r^2 • (X - Y - (a/(2*r^2) * b) • X) := by
  have h : r^2*(a/(2*r^2)*b) = a/2*b := by field_simp
  rw [smul_sub (r^2) (X-Y),smul_smul (r^2) (a/_*b),h]
  module

variable [Nonempty α]

/-- Approximation of the spin channel at all renewal lengths. The
reference spin q has one component in the chosen orthonormal basis. -/
def Transfer (F : P.Register d u) (η : Bond d) (β : ℝ) (q : One d) (v : Fin N → ℝ) (A : ℝ) :=
  ∀ j : ℕ, ‖generator P v - F.blockMap η β j (generator P v) -
    ((G.Cadj:ℂ) / (2*(u:ℂ)^2) * (blockVariance η β q j:ℂ)) • generator P v‖ ≤
    A * (s:ℝ)⁻¹ * ((s:ℝ)/u)^3 * ((j+1:ℕ):ℝ)^3

theorem spin_residual {q : One d} {A k : ℝ}
    (ht : Transfer F η β q v A) (hu : 0 < u) (L : Law) (hk : |k| * u^2 ≤ 1) :
    ‖(u:ℂ)^2 • (generator P v - F.series η β L (ph k 1) (generator P v)) -
        denominator η β L q G.Cadj u (ph k 1) • generator P v‖ ≤
      u^2 * A * (s:ℝ)⁻¹ * ((s:ℝ)/u)^3 * lengthCost L := by
  have h₁ : HasSum (fun j => (L.w j:ℂ) • generator P v) (generator P v) := by
    simpa using (L.normalized.map Complex.ofRealCLM (by fun_prop)).smul_const (generator P v)
  have h₂ := spin_series F η β L (norm_ph k 1).le (generator P v)
  have h₃ := (denominator_sum η β L q G.Cadj_pos.le hk).1.smul_const (generator P v)
  refine (((h₁.sub h₂).const_smul ((u:ℂ)^2)).sub h₃).norm_le_of_bounded
    ((L.length_moment 3).hasSum.mul_left
      (u^2 * A * (s:ℝ)⁻¹ * ((s:ℝ)/u)^3)) ?_
  intro j
  rw [scalarTerm,scalar_residual _ _ _ _ _ _ _ (Complex.ofReal_ne_zero.mpr hu.ne'),
    norm_smul,norm_smul,norm_smul,norm_pow,norm_pow,norm_ph,one_pow,one_mul,
    Complex.norm_of_nonneg hu.le,Complex.norm_of_nonneg (L.wpos _).le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ht j) (sq_nonneg u)) (L.wpos _).le).trans_eq ?_
  ring

end Kpz.ThermalRegister.Response

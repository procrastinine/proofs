import Kpz.Yangian.QuadraticTrain
import Kpz.ThermalCurrent.VertexQuadraticSize

/-!
# Uniform endpoint cost of a quadratic gate

The polynomial tangent suffices because scalar derivatives cancel.
The same inverse-width estimate holds at every real rapidity, with
no dependence on the shift of the physical Hamiltonian.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Quadratic

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    (P : Quadratic V α s h)

lemma r_lower (s : ℕ) (h u : ℝ) :
    u^2 + ((width s h)^2 - (h/6)^2) / 4 ≤ r s h u := by
  have hr : 0 ≤ r s h u := Real.sqrt_nonneg _
  have he := r_sq s h u
  unfold c at he
  nlinarith [sq_nonneg (h*u)]

lemma r_cost (s : ℕ) (hh : 0 < h) (u : ℝ) :
    (2*|u| + width s h) * s ≤ 8 * r s h u := by
  have hl := r_lower s h u
  unfold width at *
  nlinarith [sq_nonneg (4*|u| - s),sq_abs u,mul_nonneg hh.le (Nat.cast_nonneg (α:=ℝ) s)]

variable [Nonempty α] [NeZero d]

lemma norm_tangent (u : ℝ) : ‖P.tangent u‖ ≤ 2*|u| + width s h := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mul, Complex.norm_I, one_mul, norm_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, show ‖(2:ℂ)‖ = 2 by norm_num]
  exact add_le_add le_rfl P.norm_W

variable (Q : RationalSquare V) {η : Bond d} {H : Two d} {σ : ℝ} {y : Fin N → ℝ}

include Q in
theorem train_exact (he : η.h = toCfg H)
    (hi : Invariant V H) (hy : y ≠ 0) (ht : Test V H σ (V.act y)) (u : ℝ) :
    ∃ T : Train η (P.gate u), T.B = |σ|/2 * (‖P.tangent u‖ / r s h u) := by
  obtain ⟨T,hT⟩ := (P.physical Q hi hy ht u).train he
  refine ⟨T,?_⟩
  rw [hT,norm_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (r_pos s P.pos u),div_eq_mul_inv ‖P.tangent u‖,mul_comm (r s h u)⁻¹]

include Q in
theorem train_bound (he : η.h = toCfg H)
    (hi : Invariant V H) (hy : y ≠ 0) (ht : Test V H σ (V.act y)) (u : ℝ) :
    ∃ T : Train η (P.gate u), T.B * s ≤ 4 * |σ| := by
  obtain ⟨T,hT⟩ := P.train_exact Q he hi hy ht u
  refine ⟨T,?_⟩
  rw [hT,mul_assoc,div_mul_eq_mul_div ‖P.tangent u‖]
  have hc : ‖P.tangent u‖ * s / r s h u ≤ 8 :=
    (div_le_iff₀ (r_pos s P.pos u)).mpr
      ((mul_le_mul_of_nonneg_right (P.norm_tangent u) (by positivity)).trans (r_cost s P.pos u))
  exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ |σ|/2)).trans_eq (show |σ|/2 * 8 = 4*|σ| by ring)

end Kpz.ThermalCurrent.Quadratic


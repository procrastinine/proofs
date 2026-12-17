import Kpz.ThermalCurrent.VertexQuadraticImaginary
import Kpz.Yangian.QuadraticCost

/-!
# Uniform choice of rapidity for the adjoint gap

The rapidity is a large fixed multiple of the width. These estimates
bound the normalization, the distance from the identity gate and the
commutator with the averaged gate.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

lemma r_upper (s : ℕ) (hh : 0 < h) (u : ℝ) : r s h u ≤ u^2 + (width s h)^2 := by
  have hw := width_sub_pos s hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [r_sq,c]
  have hd := mul_nonneg hw.le (sq_nonneg u)
  have he := pow_le_pow_left₀ hw.le (sub_le_self ((width s h)^2) (sq_nonneg (h/6))) 2
  linarith [mul_nonneg (sq_nonneg (width s h)) (sq_nonneg u),sq_nonneg ((width s h)^2)]

lemma r_quadratic {u : ℝ} (hh : 0 < h) (hw : width s h ≤ u) : r s h u ≤ 2*u^2 := by
  linarith [r_upper s hh u,pow_le_pow_left₀ (width_pos s hh).le hw 2]

variable [Nonempty α] [NeZero d]

theorem gate_rate {u : ℝ} (hu : width s h ≤ u) :
    u * ‖(P.gate u).R - 1‖ ≤ 3 * width s h := by
  have hp := width_pos s P.pos
  have hr := r_pos s P.pos u
  have h₀ := (lt_of_lt_of_le hp hu)
  have hq : u^2 ≤ r s h u := by linarith [r_lower s h u,width_sub_pos s P.pos]
  have he : (r s h u:ℂ) • ((P.gate u).R - 1) =
      ((((u^2-r s h u:ℝ):ℂ) • (1 : PairM α (Fin d))) + P.C) +
      Complex.I • ((u:ℂ) • P.W - P.Y) := by
    rw [smul_sub,← P.normalized_L,L,C,Complex.ofReal_sub,Complex.ofReal_pow]
    module
  have hb := (norm_add_le ((((u^2-r s h u:ℝ):ℂ) • (1 : PairM α (Fin d))) + P.C)
    (Complex.I • ((u:ℂ) • P.W - P.Y))).trans (add_le_add_left
      (norm_add_le _ _) _)
  rw [← he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
    norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hq),
    norm_smul,Complex.norm_I,one_mul] at hb
  have hb' := norm_sub_le ((u:ℂ) • P.W) P.Y
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h₀] at hb'
  apply le_of_mul_le_mul_left _ h₀
  calc
    u * (u * ‖(P.gate u).R-1‖) ≤ r s h u * ‖(P.gate u).R-1‖ := by
      rw [← mul_assoc,← sq]
      gcongr
    _ ≤ _ := by
      linarith [P.norm_C,P.norm_Y,mul_le_mul_of_nonneg_left P.norm_W h₀.le,
        r_upper s P.pos u,mul_le_mul_of_nonneg_left hu hp.le,mul_nonneg h₀.le hp.le]

theorem gate_near {u : ℝ} (hu : 32 * width s h ≤ u) : ‖(P.gate u).R - 1‖ ≤ 1/8 := by
  have hw := width_pos s P.pos
  apply le_of_mul_le_mul_left _ (show 0 < u by linarith)
  linarith [P.gate_rate (u:=u) (by linarith)]

theorem kick_linear (hn' : 0 < N) (hv : 0 < V.cT) {u : ℝ}
    (hu : 4*N*curvature V*(width s h)^2 ≤ u^2 * G.Cadj)
    {X : Mat α} (hx : X ∈ P.isotype) :
    u * hn (adM (X ⊗ₖ 1) P.W) ≤ 4*r s h u*hn (P.kick u X) := by
  have hp := r_pos s P.pos u
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (hn_nonneg _))
  rw [mul_pow,P.W_energy,isotype_energy hx]
  have hh := P.kick_gap hn' hv hu hx
  linarith [mul_nonneg (sq_nonneg (r s h u)) (sq_nonneg (hn (P.kick u X)))]

end Quadratic
end Kpz.ThermalCurrent

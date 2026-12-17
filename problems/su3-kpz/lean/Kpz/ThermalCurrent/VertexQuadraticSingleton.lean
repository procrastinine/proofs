import Kpz.ThermalCurrent.VertexQuadraticProjection
import Kpz.ThermalCurrent.VertexQuadraticScaled

/-!
# The singleton Schwarz defect on the full adjoint isotype

At a rapidity proportional to the width, the register-only part of
the spin displacement has at most a quarter of the full norm. Thus a
fixed fraction of the displacement survives projection onto the
subspace with a nonconstant physical factor.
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

open Kpz.Profile.Scatter.Gap

structure Rapid (V : Rep G (Fin d)) (s : ℕ) (h u : ℝ) : Prop where
  large : 32 * width s h ≤ u
  coercive : 4*N*curvature V*(width s h)^2 ≤ u^2 * G.Cadj

theorem rapid_scale (V : Rep G (Fin d)) (hh : 0 < h) :
    ∃ K : ℝ, 0 < K ∧ ∀ {s : ℕ} {u : ℝ}, 1 ≤ s → K*(s:ℝ) ≤ u → Rapid V s h u := by
  let B := 1+h/2
  let C := Real.sqrt ((4*N*curvature V)/G.Cadj)
  have hb : 0 < B := by unfold B; positivity
  have hc : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨(32+C)*B,by positivity,?_⟩
  intro s u hs hu
  have hw : (32+C) * width s h ≤ u := by
    rw [mul_assoc] at hu
    exact (mul_le_mul_of_nonneg_left (width_le hh hs) (by positivity)).trans hu
  have hp := width_pos s hh
  constructor
  · linarith [mul_nonneg hc hp.le]
  have hm : C * width s h ≤ u := by linarith
  have hq := pow_le_pow_left₀ (by positivity) hm 2
  rw [mul_pow,Real.sq_sqrt
    (div_nonneg (mul_nonneg (by positivity) (curvature_nonneg V)) G.Cadj_pos.le),
    div_mul_eq_mul_div] at hq
  exact (div_le_iff₀ G.Cadj_pos).mp hq

variable [Nonempty α] [NeZero d] {u : ℝ} {X : Mat α}
    (hN : 0 < N) (hv : 0 < V.cT) (hr : Rapid V s h u) (hx : X ∈ P.isotype)

include hN hv hr hx

theorem projected_kick : hn (center (P.kick u X)) ≤ (1/8)* hn (P.kick u X) := by
  have hq := width_pos s P.pos
  have hu := hr.large
  have hu' : 0 < u := by linarith
  have hd := r_pos s P.pos u
  have he := congrArg hn (P.center_kick u X)
  rw [hn_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd] at he
  have he' := he.trans_le (center_norm _)
  rw [ad_skew,hn_neg,auxHom_apply] at he'
  have ht := he'.trans (P.C_derivative _)
  have hb := P.kick_linear hN hv hr.coercive hx
  apply le_of_mul_le_mul_left _ (mul_pos hu' hd)
  calc
    _ ≤ width s h * (u * hn (adM (X ⊗ₖ 1) P.W)) := by
      rw [mul_assoc,mul_left_comm (width s h)]
      exact mul_le_mul_of_nonneg_left ht hu'.le
    _ ≤ width s h * (4*r s h u*hn (P.kick u X)) := mul_le_mul_of_nonneg_left hb hq.le
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_right hu (mul_nonneg hd.le (hn_nonneg (P.kick u X)))]

theorem projected_change : hn (center (P.excursion u X)) ≤ (1/4)*hn (P.kick u X) := by
  have he : P.excursion u X =
      -(((P.gate u).R - 1)ᴴ * P.kick u X + P.kick u X) := by
    rw [P.excursion_eq,conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,one_mul,sub_add_cancel]
  rw [he,map_neg,hn_neg,map_add]
  refine (hn_add_le _ _).trans ?_
  have hh := (center_norm _).trans (left_hn ((P.gate u).R-1)ᴴ (P.kick u X))
  rw [Matrix.l2_opNorm_conjTranspose] at hh
  exact (add_le_add (hh.trans (mul_le_mul_of_nonneg_right
    (P.gate_near hr.large) (hn_nonneg _))) (P.projected_kick hN hv hr hx)).trans_eq (by ring)

theorem projected_loss : hn (P.kick u X)^2 ≤ 2 * hn (P.residual u X)^2 := by
  have hp := P.projected_change hN hv hr hx
  have he := center_norm_sq (P.excursion u X)
  rw [P.excursion_norm,← P.residual_eq] at he
  nlinarith [pow_le_pow_left₀ (hn_nonneg _) hp 2,sq_nonneg (hn (P.kick u X))]

theorem singleton_loss :
    (d:ℝ)*V.cT*G.Cadj * hn X^2 ≤ 96*u^2*hn (P.residual u X)^2 := by
  have hk := P.kick_gap hN hv hr.coercive hx
  have hw := width_pos s P.pos
  have hu := hr.large
  have hp : 0 < u := by linarith
  have hq := pow_le_pow_left₀ (r_pos s P.pos u).le
    (r_quadratic P.pos (show width s h ≤ u by linarith)) 2
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  refine (le_of_eq (by ring : u^2*((d:ℝ)*V.cT*G.Cadj * hn X^2) =
    d*V.cT*(u^2*G.Cadj)*hn X^2)).trans (hk.trans ?_)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) (P.projected_loss hN hv hr hx)
    (sq_nonneg _) (by positivity)).trans_eq (by ring)

end Quadratic
end Kpz.ThermalCurrent

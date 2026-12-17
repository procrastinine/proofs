import Kpz.ThermalCurrent.VertexQuadraticGapForm

/-!
# A lower bound simultaneous on all copies of the adjoint

The cubic relation controls the second commutator for every
equivariant matrix. Combining it with symmetrization proves the
coercive estimate on uT−J without any multiplicity assumption.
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

def curvature (V : Rep G (Fin d)) := (5/2)*‖V.T‖ * (1 + G.Cadj)

lemma curvature_nonneg (V : Rep G (Fin d)) : 0 ≤ curvature V := by
  have := G.Cadj_pos
  unfold curvature
  positivity

variable [Nonempty α] [NeZero d] {P}
variable (hm : P.Vector M) (hv : 0 < V.cT)

include hm hv

lemma Vector.second (a b : Fin N) :
    hn (adM (adM (P.J a) (P.J b)) (M a)) ≤
      curvature V * (width s h)^2 * hn (M a) := by
  have hr := hm.gradient a
  have he := (single_le_sum (s:=univ)
    (f:=fun c => hn (adM (adM (P.J c) (P.J b)) (M a))^2)
    (fun _ _ => sq_nonneg _) (mem_univ a)).trans (P.cubic_gradient hv b (M a))
  rw [hr] at he
  have hv' := G.Cadj_pos
  refine le_of_sq_le_sq (he.trans ?_) (mul_nonneg
    (mul_nonneg (curvature_nonneg _) (sq_nonneg _)) (hn_nonneg _))
  unfold curvature
  have hw : (5/2)*‖V.T b‖*(width s h)^2 ≤ (5/2)*‖V.T‖*(width s h)^2 := by
    gcongr
    exact norm_le_pi_norm V.T b
  have hq : G.Cadj ≤ (1+G.Cadj)^2 := by nlinarith
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hw 2)
    (mul_le_mul_of_nonneg_right hq (sq_nonneg _)) (by positivity) (by positivity)).trans_eq ?_
  ring

lemma Vector.error (a b : Fin N) :
    -(ip (M b) (adM (adM (P.J a) (P.J b)) (M a))) ≤
      (curvature V * (width s h)^2 / 2) * (hn (M b)^2 + hn (M a)^2) := by
  refine (ip_lower _ _).trans ((mul_le_mul_of_nonneg_left (hm.second hv a b)
    (hn_nonneg _)).trans ?_)
  have hh := mul_nonneg (mul_nonneg (curvature_nonneg V) (sq_nonneg (width s h)))
    (sq_nonneg (hn (M b) - hn (M a)))
  linarith

theorem Vector.cross :
    -(∑ b, ∑ a, ip (adM (P.J a) (M b)) (adM (P.J b) (M a))) ≤
      N * curvature V * (width s h)^2 * ∑ b, hn (M b)^2 := by
  have h (a b : Fin N) := P.jacobi_product a b (M b) (M a)
  simp_rw [h,Finset.sum_add_distrib]
  have hp : 0 ≤ ∑ b, ∑ a, ip (adM (P.J b) (M b)) (adM (P.J a) (M a)) := by
    have he := sq_nonneg (hn (∑ b, adM (P.J b) (M b)))
    rw [← ip_self,ip_sum] at he
    simp only [ip_sum'] at he
    exact he
  have hu := sum_le_sum (s:=univ) fun b _ => sum_le_sum (s:=univ) fun a _ => hm.error hv a b
  simp only [sum_neg_distrib,← Finset.mul_sum,Finset.sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  linarith

/-- The lower bound holds for every rapidity. Its coefficient is
positive once the rapidity exceeds a fixed multiple of the width. -/
theorem Vector.bound (u : ℝ) :
    (u^2 * G.Cadj - 2*N*curvature V*(width s h)^2) * (∑ b, hn (M b)^2) ≤
      6 * ∑ b, Casimir.energy (P.moment u) (M b) := by
  linarith [hm.compare u,hm.symmetric u,hm.cross hv]

theorem Vector.gap {u : ℝ} (hu : 4*N*curvature V*(width s h)^2 ≤ u^2 * G.Cadj) :
    u^2 * G.Cadj * (∑ b, hn (M b)^2) ≤
      12 * ∑ b, Casimir.energy (P.moment u) (M b) := by
  linarith [hm.bound hv u,mul_le_mul_of_nonneg_right hu
    (sum_nonneg (s:=univ) fun b _ => sq_nonneg (hn (M b)))]

end Quadratic
end Kpz.ThermalCurrent

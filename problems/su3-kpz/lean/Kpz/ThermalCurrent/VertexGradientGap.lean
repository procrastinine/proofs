import Kpz.ThermalCurrent.VertexGradientProjection

/-!
# A derivative estimate for all spectral phases

The commutator of a bounded spectral function is controlled by those
of the projections. This gives a common bound for every rapidity,
independent of the internal separation of split Casimirs.
-/

noncomputable section

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep S.𝔤 α} {Sec : LaxData.Sectors A.T} {e : Fin (Sec.k+1) → ℝ}

namespace Casimir

namespace Gradient

variable {M : Type} [Fintype M]

lemma op_le (P : PairSpectrum A S.V M) {z : M → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (Y : PairM α (Fin d)) :
    hn (adM (P.op z) Y)^2 ≤ 4*(∑ j, hn (adM (P.P j) Y)^2) := by
  rw [op_energy,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (left_le P _ i) (by norm_num))
  rw [← sum_right P,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases he : i = j
  · rw [he,sub_self,norm_zero,zero_pow two_ne_zero,zero_mul]
    positivity
  have ha : P.P i * adM (P.P i) Y * P.P j = P.P i * Y * P.P j := by
    rw [ad_apply,mul_sub,sub_mul,← mul_assoc (P.P i) (P.P i),P.idem,
      mul_assoc (P.P i) (Y * P.P i),mul_assoc Y,P.orth _ _ he,mul_zero,mul_zero,sub_zero]
  rw [ha]
  have hh : ‖z i-z j‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (hz i) (hz j)).trans_eq (by norm_num))
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq
    (by norm_num)) (sq_nonneg _)

end Gradient

variable [Nonempty α] [NeZero d] {s K : ℝ} {M : Type} [Fintype M]

/-- A sector frame estimate suffices for both spectral derivatives.
No gap among all distinct eigenvalues is required. -/
theorem gradient_gap (P : PairSpectrum A S.V M)
    (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (hK : 0 ≤ K) (hg : ∀ i Y, s^2 * (∑ p : α × α, hn (adM (Sec.P i (unit p)) Y)^2) ≤
      K * e i * intensity (A:=A) Sec i * energy A.T Y) :
    (∀ Y : Matrix α α ℂ, s^2 * (∑ j, hn (adM (P.P j) (auxHom α _ Y))^2) ≤
      2*max 1 (4*(N:ℝ)*K)*hn (adM (Xof A) (auxHom α _ Y))^2) ∧
    (∀ {z : M → ℂ}, (∀ i, ‖z i‖ ≤ 1) → ∀ Y : Matrix α α ℂ,
      s^2 * hn (adM (P.op z) (auxHom α _ Y))^2 ≤
        4*max 1 (4*(N:ℝ)*K)*hn (adM (Xof A) (auxHom α _ Y))^2) := by
  have hp := Gradient.projection_bound P he hK hg
  have hb : 4*(N:ℝ)*K ≤ max 1 (4*(N:ℝ)*K) := le_max_right _ _
  constructor
  · intro Y
    exact (hp Y).trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left (1:ℝ) (4*N*K)])
      (sq_nonneg _))
  intro z hz Y
  apply (mul_le_mul_of_nonneg_left (Gradient.op_le P hz (auxHom α _ Y)) (sq_nonneg s)).trans
  rw [mul_left_comm, mul_assoc 4]
  exact mul_le_mul_of_nonneg_left ((hp Y).trans (mul_le_mul_of_nonneg_right hb
    (sq_nonneg _))) (by norm_num)

end Casimir
end Kpz.ThermalRegister

import Kpz.Profile.ScatterGapReverse

/-!
# A site-dimension independent adjoint spectral gap
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.Gap

open Casimir Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {W S X : Tensor ι d} {ρ L : ℝ}

/-- The dimension enters on the left because the trace in the derivative
counts one more site than the trace in the mass. -/
theorem Quadratic.whole_site (h : Quadratic W S ρ L) (hx : Covariant S X)
    (hs : ‖flatten S‖ ≤ L) :
    d*mass X ≤ 314*L^2*Gap.energy W X := by
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos _)
  have he (p q r : Index d) :
      pair (term W S X p q r) (cyclicPair W S X p q r) =
        pair (term W S X p q r) (linearTerm W S X p q r) -
          shiftedPair W S X ρ p q r + reflectedPair W S X ρ p q r := by
    rw [h.linearized hx,linearTerm,shiftedPair,reflectedPair]
    simp only [block, pair_sub, pair_smul]
    ring
  have h₀ := h.cyclic_lower hx
  simp only [he,sum_sub_distrib,sum_add_distrib] at h₀
  have h₁ := (abs_le.mp (h.linear_bound hx hs)).2
  have h₂ := (abs_le.mp (hx.exchange_bound h.op_norm.le h.size h.nonneg h.upper
    (h.trace_bounds hs).1)).1
  have h₃ := (abs_le.mp (h.reflected_bound hx hs)).2
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₀,h₁,h₂,h₃]

open Cut Kpz.Rows Kpz.Rows.Gate

variable {G : Gate ι d}

lemma energy_loss (G : Gate ι d) (X : Tensor ι d) :
    energy (gateTensor G) X ≤ 4*d*(mass X - mass (channelTensor G X)) := by
  have he (q : Index d) :
      (∑ p, hn (deriv (gateTensor G) X p q)^2) =
        hn (adM G.R (auxHom ι (Fin d) (block X q)))^2 := by
    rw [Fintype.sum_prod_type]
    simp only [deriv,block,comm_block]
    exact (flatten_energy (flatten.symm (adM G.R (auxHom ι (Fin d) (block X q))))).symm.trans
      (by rw [AlgEquiv.apply_symm_apply])
  rw [energy,sum_comm]
  simp only [he]
  refine (sum_le_sum (fun q _ => commutator_loss G (block X q))).trans_eq ?_
  simp only [← mul_sum,sum_sub_distrib,Fintype.sum_prod_type,block,mass]
  rfl

/-- For a covariant tensor the inverse spectral gap is at most
1256 times the squared bound on the full spin matrix. -/
theorem Quadratic.gap (h : Quadratic (gateTensor G) S ρ L) (hx : Covariant S X) :
    mass X ≤ 1256 * L^2 * (mass X - mass (channelTensor G X)) := by
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos _)
  apply le_of_mul_le_mul_left _ hp
  refine (h.whole_site hx h.operator).trans ((mul_le_mul_of_nonneg_left (energy_loss G X)
    (by positivity : 0 ≤ 314 * L^2)).trans_eq ?_)
  ring

end Kpz.Profile.Scatter.Gap

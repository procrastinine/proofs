module

public import Squeezing.WardReflection
public import Squeezing.HybridGibbs

@[expose] public section

/-!
# Comparison with a transfer operator

Imaginary-time evolution shifted by E is bounded below in quadratic
form by the tangent line to the exponential. Evaluating this line on
ψ + u z is enough to recover the full variational response.
-/

noncomputable section
namespace Squeezing.Ward
open GuardHilbert TowerIdentity HybridGibbs ChainOperators
open scoped InnerProductSpace Topology

variable {N : ℕ} {ι : Type*} [Fintype ι]

/-- Evolution for imaginary time τ after shifting the reference energy. -/
def weight (H : Op N) (E τ : ℝ) : Op N :=
  NormedSpace.exp ((-(τ : ℂ)) • above H E)

theorem diagonal_form (H : Op N) (b : OrthonormalBasis ι ℂ (Space N)) (e : ι → ℝ)
    (he : ∀ i, H (b i) = (e i : ℂ) • b i) (v : Space N) :
    expval H v = ∑ i, e i * ‖inner ℂ (b i) v‖^2 := by
  have hv := congrArg (fun w => H w) (b.sum_repr v)
  dsimp only at hv
  rw [expval, ← hv, map_sum, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_smul, he, inner_smul_right, inner_smul_right, b.repr_apply_apply,
    ← inner_conj_symm (𝕜 := ℂ) v (b i), ← mul_left_comm, Complex.mul_conj,
    Complex.re_ofReal_mul, Complex.ofReal_re, Complex.sq_norm]

theorem weight_eigen (H : Op N) (E τ e : ℝ) (v : Space N) (he : H v = (e : ℂ) • v) :
    weight H E τ v = (Real.exp (τ*(E-e)) : ℂ) • v := by
  rw [weight, Complex.ofReal_exp]
  apply exp_eigen
  change -(τ : ℂ) • (H v - (E : ℂ) • v) = _
  rw [he, ← sub_smul, smul_smul]
  congr 1
  push_cast
  ring

theorem weight_lower {H : Op N} (hH : H.toLinearMap.IsSymmetric) (E τ : ℝ) (v : Space N) :
    ‖v‖^2 - τ * (expval H v - E * ‖v‖^2) ≤ expval (weight H E τ) v := by
  obtain ⟨b,e,he⟩ := eigenbasis H hH
  rw [diagonal_form H b e he, diagonal_form (weight H E τ) b
      (fun i => Real.exp (τ*(E-e i))) (fun i => weight_eigen H E τ _ _ (he i)),
    ← b.sum_sq_norm_inner_right v, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (τ*(E-e i)))
    (sq_nonneg ‖inner ℂ (b i) v‖)]

variable {H Q : Op N} {ψ : Space N} {E : ℝ}

theorem field_symmetric (hH : H.toLinearMap.IsSymmetric) (hQ : Q.toLinearMap.IsSymmetric)
    (u : ℝ) : (field H Q u).toLinearMap.IsSymmetric :=
  hH.sub (LinearMap.IsSymmetric.smul (Complex.conj_ofReal u) hQ)

/-- A comparison in quadratic form suffices. The perturbation need not
be diagonal in an unperturbed energy eigenbasis. -/
theorem weight_trial (g : Ground H E ψ) (hQ : Q.toLinearMap.IsSymmetric)
    (h0 : inner ℂ ψ (Q ψ) = 0) (z : Space N) (u τ : ℝ) :
    ‖trial ψ z u‖^2 + τ*u^2 * (response H Q E ψ z + u * expval Q z) ≤
      expval (weight (field H Q u) E τ) (trial ψ z u) := by
  refine le_trans ?_ (weight_lower (field_symmetric g.symmetric hQ u) E τ (trial ψ z u))
  have ht : expval (above H E) (trial ψ z u) = u^2 * expval (above H E) z := by
    have hz : above H E ψ = 0 := by simpa using! g.above_zero 1
    rw [trial_form (above_symmetric g.symmetric E)]
    simp [hz, expval]
  have hq : expval Q ψ = 0 := by rw [expval, h0]; rfl
  rw [above_form] at ht
  rw [field_form, trial_form hQ, hq, response]
  linarith only [congrArg (fun r => τ*r) ht]

end Squeezing.Ward

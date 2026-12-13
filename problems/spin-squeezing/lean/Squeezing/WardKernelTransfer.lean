module

public import Squeezing.WardTransfer
public import Squeezing.WardKernel

@[expose] public section

/-!
# Transfer norms from history amplitudes

Imaginary-time evolution on either reflected system has a norm bound
from its ground energy. A contraction between the two sets of history
amplitudes then satisfies the norm hypothesis of the transfer criterion.
-/

noncomputable section
namespace Squeezing.Ward
open GuardHilbert TowerIdentity HybridGibbs ChainOperators Filter
open scoped InnerProductSpace Topology

variable {N : ℕ} {H Q U Z : Op N} {E τ b c : ℝ}

/-- A lower energy bound gives a norm bound for the shifted evolution. -/
theorem weight_bound (hH : H.toLinearMap.IsSymmetric) (E : ℝ) (hτ : 0 ≤ τ)
    (hb : ∀ v, b * ‖v‖^2 ≤ expval H v) :
    ‖weight H E τ‖ ≤ Real.exp (τ*(E-b)) := by
  obtain ⟨B,e,he⟩ := eigenbasis H hH
  have hall (i) : b ≤ e i := by
    have h := hb (B i)
    rwa [level_expval H (B i) _ (B.norm_eq_one _) (he i), B.norm_eq_one, one_pow, mul_one] at h
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le ?_
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← B.sum_sq_norm_inner_right, mul_pow, ← B.sum_sq_norm_inner_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have heq : inner ℂ (B i) (weight H E τ v) =
      (Real.exp (τ*(E-e i)) : ℂ) * inner ℂ (B i) v := by
    have hv := congrArg (fun w => weight H E τ w) (B.sum_repr v)
    dsimp only at hv
    rw [← hv, map_sum, inner_sum]
    simp only [map_smul, weight_eigen _ _ _ _ _ (he _), inner_smul_right,
      B.inner_eq_ite, B.repr_apply_apply]
    simp [mul_comm]
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
  gcongr
  exact hall i

theorem weight_contraction (hH : H.toLinearMap.IsSymmetric) (hτ : 0 ≤ τ)
    (hb : ∀ v, E * ‖v‖^2 ≤ expval H v) : ‖weight H E τ‖ ≤ 1 := by
  simpa using! weight_bound hH E hτ hb

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ F] [Nontrivial F] {p : Halves (Space N) F}

theorem kernel_weight_bound (hH : H.toLinearMap.IsSymmetric) (hQ : Q.toLinearMap.IsSymmetric)
    (hτ : 0 ≤ τ) (hb : ∀ v, b * ‖v‖^2 ≤ expval H v)
    (hc : ∀ v, c * ‖v‖^2 ≤ expval Q v) {T : Op N} {M : W →L[ℂ] W}
    (k : p.Kernel T (weight H E τ) (weight Q E τ) M) (hm : ‖M‖ ≤ 1) :
    ‖T‖ ≤ Real.exp (τ * (E - (b+c)/2)) := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.exp_pos _).le
  refine k.norm_sq.trans ?_
  calc
    _ ≤ 1^2 * Real.exp (τ*(E-b)) * Real.exp (τ*(E-c)) := by
      have h₁ := weight_bound hH E hτ hb
      have h₂ := weight_bound hQ E hτ hc
      gcongr
    _ = _ := by
      rw [one_pow, one_mul, ← Real.exp_add, sq, ← Real.exp_add]
      congr 1
      ring

theorem kernel_norm (hH : H.toLinearMap.IsSymmetric)
    (hU : U.toLinearMap.IsSymmetric) (hZ : Z.toLinearMap.IsSymmetric)
    (hτ : 0 ≤ τ) {T : ℝ → Op N} {M : ℝ → W →L[ℂ] W}
    (hk : ∀ᶠ u : ℝ in 𝓝 0, ‖M u‖ ≤ 1 ∧ Nonempty (p.Kernel (T u)
      (weight (field H U u) E τ) (weight (field H Z u) E τ) (M u))) :
    TransferNorm H U Z E τ T := by
  filter_upwards [hk] with u hu
  intro b c hb hc
  obtain ⟨hm,⟨k⟩⟩ := hu
  exact kernel_weight_bound (field_symmetric hH hU u) (field_symmetric hH hZ u) hτ hb hc k hm

end Squeezing.Ward

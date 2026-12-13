module

public import Squeezing.FieldGroundCharge

@[expose] public section

/-!
# A squeezed state obtained by filtering a neutral ordered vector

A neutral spin state and the state obtained by applying the order operator X
belong to orthogonal charge sectors. Their balanced superposition has charge
variance exactly one half. The collective X mean is the root-mean-square
value of X before filtering. The energy identity for this same vector gives
a low-energy squeezed state from any ordered neutral energy eigenstate.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators FieldRotation Exchange
open scoped InnerProductSpace

variable {N : ℕ}

theorem neutral_orthogonal {g : Space N} (hg : jz N g = 0) :
    inner ℂ g (jx N g) = 0 :=
  charge_orthogonal (q := 0) (by simp [hg]) (Commute.one_left _)

/-- X maps the zero-charge sector into the sum of the charge ±1 sectors. -/
theorem neutral_shift {g : Space N} (hg : jz N g = 0) :
    jz N (jz N (jx N g)) = jx N g := by
  have h := congrArg (fun A : Op N => A g) (spin_frequency N)
  change jz N (jz N (jx N g) - jx N (jz N g)) -
    (jz N (jx N (jz N g)) - jx N (jz N (jz N g))) = _ at h
  simpa [hg] using! h

theorem x_weighted_charge (N : ℕ) : comm (jx N) (comm (jz N) (jx N)) = -jz N := by
  obtain ⟨hxy, _, hzx⟩ := HybridCasimir.spin_algebra N
  let Y := transverse N 1 0
  have hx : comm (jz N) (jx N) = Complex.I • Y := hzx
  have hy : comm (jx N) Y = Complex.I • jz N := hxy
  have h : comm (jx N) (Complex.I • Y) = Complex.I • comm (jx N) Y := by
    apply ContinuousLinearMap.ext
    intro v
    change jx N (Complex.I • Y v) - Complex.I • Y (jx N v) =
      Complex.I • (jx N (Y v) - Y (jx N v))
    rw [map_smul, smul_sub]
  rw [hx, h, hy, smul_smul, Complex.I_mul_I, neg_one_smul]

theorem neutral_charge {g : Space N} (hg : jz N g = 0) : expval (jz N) (jx N g) = 0 := by
  have ht := double_commutator (jz N) (jx N) g 0 (z_symmetric N) (x_symmetric N)
    (by simp [hg])
  rw [x_weighted_charge, show expval (-jz N) g = 0 by simp [expval, hg]] at ht
  linarith

theorem neutral_moments {g : Space N} (hg : jz N g = 0) (hu : ‖g‖ = 1)
    (hp : 0 < ‖jx N g‖) :
    let ψ := balanced g
    ‖ψ‖ = 1 ∧ expval (jx N) ψ = ‖jx N g‖ ∧ expval (jz N) ψ = 0 ∧
      variance (jz N) ψ = 1/2 := by
  have he : jz N g = ((0:ℝ) : ℂ) • g := by simp [hg]
  obtain ⟨hψ,hx⟩ := balanced_moments he hu hp
  have hz : expval (jz N) (balanced g) = 0 := by
    change expval (jz N) (((1/Real.sqrt 2 : ℝ) : ℂ) • trial g (jx N g) (1/‖jx N g‖)) = 0
    rw [scaled_form, trial_form (z_symmetric N), neutral_charge hg]
    simp [expval, hg]
  refine ⟨hψ, hx, hz, ?_⟩
  rw [variance, hz, expval_square (z_symmetric N)]
  simpa using! balanced_charge he hp

/-- A measurement outcome obtained with a contraction linear in X. -/
def linearFilter (N : ℕ) (σ : ℝ) : Op N :=
  ((σ/N : ℝ) : ℂ) • (1 : Op N) + ((1/(N:ℝ) : ℝ) : ℂ) • jx N

theorem linearFilter_bound (hN : 0 < (N : ℝ)) (σ : ℝ) (hσ : 0 ≤ σ) (hs : σ ≤ N/2)
    (w : Space N) : ‖linearFilter N σ w‖ ≤ ‖w‖ := by
  change ‖((σ/N : ℝ) : ℂ) • w + ((1/(N:ℝ) : ℝ) : ℂ) • jx N w‖ ≤ _
  apply le_trans (norm_add_le _ _)
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hx : ‖jx N w‖ ≤ N/2*‖w‖ := ((jx N).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (jx_norm N) (norm_nonneg _))
  field_simp
  linarith only [hx, mul_le_mul_of_nonneg_right hs (norm_nonneg w)]

theorem linearFilter_state (g : Space N) (hp : 0 < ‖jx N g‖) :
    linearFilter N ‖jx N g‖ g = ((Real.sqrt 2 * ‖jx N g‖ / N : ℝ) : ℂ) • balanced g := by
  let σ := ‖jx N g‖
  have hs : 0 < σ := hp
  have h₁ : Real.sqrt 2 * σ / N * (1 / Real.sqrt 2) = σ / N := by
    have hh : 0 < Real.sqrt 2 := by positivity
    field_simp
  have h₂ : σ / N * (1 / σ) = 1 / N := by field_simp
  change ((σ / N : ℝ) : ℂ) • g + ((1/(N : ℝ) : ℝ) : ℂ) • jx N g =
    ((Real.sqrt 2 * σ / N : ℝ) : ℂ) • (((1 / Real.sqrt 2 : ℝ) : ℂ) •
      (g + ((1 / σ : ℝ) : ℂ) • jx N g))
  rw [smul_smul, ← Complex.ofReal_mul, h₁, smul_add, smul_smul, ← Complex.ofReal_mul, h₂]

/-- The outcome producing the squeezed state has size-independent
probability at least 2a whenever the second moment is at least aN². -/
theorem neutral_success {g : Space N} {a : ℝ}
    (hN : 0 < (N : ℝ)) (ha : 0 < a) (hg : jz N g = 0) (hu : ‖g‖ = 1)
    (horder : a*(N : ℝ)^2 ≤ ‖jx N g‖^2) :
    (∀ w, ‖linearFilter N ‖jx N g‖ w‖ ≤ ‖w‖) ∧
    linearFilter N ‖jx N g‖ g = ((Real.sqrt 2 * ‖jx N g‖ / N : ℝ) : ℂ) • balanced g ∧
    2*a ≤ ‖linearFilter N ‖jx N g‖ g‖^2 := by
  have hp : 0 < ‖jx N g‖ := by nlinarith [norm_nonneg (jx N g), mul_pos ha (sq_pos_of_pos hN)]
  have hs : ‖jx N g‖ ≤ N/2 := by
    simpa only [hu, mul_one] using! ((jx N).le_opNorm g).trans
      (mul_le_mul_of_nonneg_right (jx_norm N) (norm_nonneg _))
  refine ⟨linearFilter_bound hN _ (norm_nonneg _) hs, linearFilter_state g hp, ?_⟩
  rw [linearFilter_state g hp, rsmul_norm_sq, (neutral_moments hg hu hp).1, div_pow,
    mul_pow, Real.sq_sqrt (by norm_num)]
  field_simp
  linarith

/-- A neutral eigenvector with macroscopic second moment yields an
explicit Heisenberg-scaling spin state at energy distance O(1/N). The
Hamiltonian need only have an extensive double commutator with X. -/
theorem neutral_squeezing {H : Op N} {g : Space N} {E a K : ℝ}
    (hH : H.toLinearMap.IsSymmetric) (he : H g = (E : ℂ) • g)
    (hg : jz N g = 0) (hu : ‖g‖ = 1) (hN : 0 < (N : ℝ)) (ha : 0 < a)
    (horder : a*(N : ℝ)^2 ≤ ‖jx N g‖^2)
    (hlocal : ‖comm (jx N) (comm H (jx N))‖ ≤ K*N) :
    let ψ := balanced g
    ‖ψ‖ = 1 ∧ expval (jx N) ψ = ‖jx N g‖ ∧ expval (jz N) ψ = 0 ∧
    variance (jz N) ψ = 1/2 ∧ |expval H ψ - E| ≤ K/(4*a*N) ∧
    Conjecture.squeezeWitness ψ (1/(2*a*N)) := by
  have hp : 0 < ‖jx N g‖ := by nlinarith [norm_nonneg (jx N g), mul_pos ha (sq_pos_of_pos hN)]
  obtain ⟨hψ, hx, hz, hv⟩ := neutral_moments hg hu hp
  refine ⟨hψ, hx, hz, hv, ?_, axial_witness (by positivity) (hx.symm ▸ hp) hz ?_⟩
  · exact ordered_energy_bound H (jx N) g E ‖jx N g‖ N a K hH (x_symmetric N) hu he
      (neutral_orthogonal hg) rfl hN ha horder hlocal
  · rw [hv, hx]
    field_simp
    linarith

end Squeezing.FieldGround

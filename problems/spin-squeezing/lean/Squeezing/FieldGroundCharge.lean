module

public import Squeezing.FieldGroundSpin
public import Squeezing.WardCommutator

@[expose] public section

/-!
# Charge sectors and the collective order fluctuation

A vector of definite charge has equal second moments along the two planar
axes. Applying X to the vector changes the charge by one unit in either
direction. A balanced superposition with the initial vector converts its
macroscopic second moment into an extensive first moment.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators FieldRotation Exchange
open scoped InnerProductSpace

variable {N : ℕ} {q : ℝ} {g : Space N}

theorem charge_phase (hg : jz N g = (q : ℂ) • g) (θ : ℝ) :
    rot θ g = Complex.exp ((-(θ : ℂ) * Complex.I) * q) • g := by
  apply PiLp.ext
  intro x
  change Complex.exp ((-(θ : ℂ) * Complex.I) * ∑ i, z x i) * g x =
    Complex.exp ((-(θ : ℂ) * Complex.I) * q) * g x
  by_cases hz : g x = 0
  · simp [hz]
  have he : (∑ i, z x i) * g x = (q : ℂ) * g x := congrArg (fun w : Space N => w x) hg
  rw [mul_right_cancel₀ hz he]

theorem rotated_pair (hg : jz N g = (q : ℂ) • g) (θ : ℝ) (A B : Op N) :
    inner ℂ (A (rot θ g)) (B (rot θ g)) = inner ℂ (A g) (B g) := by
  rw [charge_phase hg, map_smul, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
  have he : (starRingEnd ℂ) (Complex.exp ((-(θ : ℂ) * Complex.I) * q)) *
      Complex.exp ((-(θ : ℂ) * Complex.I) * q) = 1 := by
    rw [← Complex.exp_conj, map_mul, map_mul, map_neg, Complex.conj_ofReal,
      Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    ring_nf
    simp
  rw [he, one_mul]

theorem charge_orthogonal (hg : jz N g = (q : ℂ) • g) {A : Op N}
    (hA : Commute A (jz N)) : inner ℂ (A g) (jx N g) = 0 := by
  have h := rotated_pair hg Real.pi A (jx N)
  rw [x_flip, charge_rotation hA, inner_neg_right, rot_inner] at h
  linear_combination -h/2

theorem charge_cubic (hg : jz N g = (q : ℂ) • g) : expval (jx N) (jx N g) = 0 := by
  have h := rotated_pair hg Real.pi (jx N) ((jx N).comp (jx N))
  simp only [ContinuousLinearMap.comp_apply, x_flip, map_neg, neg_neg, inner_neg_left,
    rot_inner] at h
  unfold expval
  have hr := congrArg Complex.re h
  rw [Complex.neg_re] at hr
  linarith

theorem equal_planar (hg : jz N g = (q : ℂ) • g) :
    ‖transverse N 1 0 g‖^2 = ‖jx N g‖^2 := by
  have hy : transverse N 1 0 (rot (Real.pi/2) g) = rot (Real.pi/2) (jx N g) := by
    have h := spin_rotate (Real.pi/2) 1 0 0 g
    have ht (y : Space N) : transverse N 0 0 y = 0 := by
      rw [HybridCasimir.transverse_split]
      change ((0 : ℝ) : ℂ) • transverse N 1 0 y + ((0 : ℝ) : ℂ) • jz N y = 0
      simp
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_zero, add_zero,
      sub_zero, spin, add_apply, smul_apply, ht, Complex.ofReal_zero,
      Complex.ofReal_one, zero_smul, one_smul, zero_add] at h
    exact h
  have h := rotated_pair hg (Real.pi/2) (transverse N 1 0) (transverse N 1 0)
  rw [hy, rot_inner] at h
  rw [← norm_square, ← norm_square (jx N g), h]

/-- A balanced superposition of g and Xg, normalized for a unit vector g
of definite charge with nonzero order fluctuation. -/
def balanced (g : Space N) : Space N := filtered (jx N) g ‖jx N g‖

theorem sqrt_factor : (1 / Real.sqrt 2 : ℝ)^2 = 1/2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem rsmul_norm_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (s : ℝ) (v : V) : ‖(s : ℂ) • v‖^2 = s^2 * ‖v‖^2 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem balanced_moments (hg : jz N g = (q : ℂ) • g) (hu : ‖g‖ = 1)
    (hp : 0 < ‖jx N g‖) :
    ‖balanced g‖ = 1 ∧ expval (jx N) (balanced g) = ‖jx N g‖ := by
  let r := 1/Real.sqrt 2
  let s := 1/‖jx N g‖
  let ψ := (r : ℂ) • trial g (jx N g) s
  have h0 : inner ℂ g (jx N g) = 0 := charge_orthogonal hg (Commute.one_left _)
  have h1 : expval (jx N) g = 0 := by simp [expval, h0]
  have hr : r^2 = 1/2 := sqrt_factor
  constructor
  · have h : ‖ψ‖^2 = 1 := by
      dsimp only [ψ]
      rw [rsmul_norm_sq, hr, trial_norm, hu, h0, Complex.zero_re]
      unfold s
      field_simp
      ring
    change ‖ψ‖ = 1
    nlinarith [norm_nonneg ψ]
  · change expval (jx N) ψ = _
    dsimp only [ψ]
    rw [scaled_form, hr, trial_form (x_symmetric N), h1, charge_cubic hg, norm_square]
    unfold s
    field_simp
    ring

/-- The added charge has fixed second moment 1/2, measured from the input
eigenvalue. This identity does not require a spin inversion symmetry. -/
theorem balanced_charge (hg : jz N g = (q : ℂ) • g) (hp : 0 < ‖jx N g‖) :
    ‖jz N (balanced g) - (q : ℂ) • balanced g‖^2 = 1/2 := by
  have h : jz N (jx N g) - jx N (jz N g) = Complex.I • transverse N 1 0 g :=
    congrArg (fun A : Op N => A g) (HybridCasimir.spin_algebra N).2.2
  rw [hg, map_smul] at h
  let r := 1/Real.sqrt 2
  let s := 1/‖jx N g‖
  have he : jz N (balanced g) - (q : ℂ) • balanced g =
      (r : ℂ) • ((s : ℂ) • (Complex.I • transverse N 1 0 g)) := by
    change jz N ((r : ℂ) • (g + (s : ℂ) • jx N g)) -
      (q : ℂ) • ((r : ℂ) • (g + (s : ℂ) • jx N g)) = _
    rw [map_smul, map_add, map_smul, hg, smul_comm (q : ℂ) (r : ℂ), ←smul_sub, smul_add,
      add_sub_add_left_eq_sub, smul_comm (q : ℂ) (s : ℂ), ←smul_sub, h]
  rw [he, rsmul_norm_sq, rsmul_norm_sq, norm_smul, Complex.norm_I, one_mul, equal_planar hg]
  unfold r s
  rw [sqrt_factor]
  field_simp

theorem balanced_charge_norm (hg : jz N g = (q : ℂ) • g) (hu : ‖g‖ = 1)
    (hp : 0 < ‖jx N g‖) : ‖jz N (balanced g)‖ ≤ |q| + 1 := by
  have hd := balanced_charge hg hp
  have hh : ‖jz N (balanced g) - (q : ℂ) • balanced g‖ ≤ 1 := by nlinarith
  have ht := norm_add_le (jz N (balanced g) - (q : ℂ) • balanced g) ((q : ℂ) • balanced g)
  rw [sub_add_cancel, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    (balanced_moments hg hu hp).1] at ht
  linarith

end Squeezing.FieldGround

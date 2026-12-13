module

public import Squeezing.FieldGroundVirial

@[expose] public section

/-!
# Coupled moment bounds in the two planar directions

The energy inequality with the field reversed can be tested on
ψ + s Xψ, where ψ is a ground state in the original field. The
discriminant controls the second moment of X in terms of its mean
and the corresponding double commutator. For a rotational magnet,
the sum rule in the other direction closes the two inequalities.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture ChargeTorque
open scoped InnerProductSpace

section General
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {H X : V →L[ℂ] V} {h E : ℝ} {ψ : V}

theorem SignSymmetry.mean_nonneg (hs : SignSymmetry H X) (g : Ground (field H X h) E ψ)
    (hh : 0 < h) : 0 ≤ expval X ψ := by
  have h₁ := hs.reverse g ψ
  have h₂ := g.mean
  rw [field_form, g.unit, one_pow, mul_one] at h₁
  rw [field_form] at h₂
  exact nonneg_of_mul_nonneg_right (by linarith only [h₁,h₂] : 0 ≤ h*expval X ψ) hh

theorem field_parallel (H X : V →L[ℂ] V) (h : ℝ) :
    comm (field H X h) X = comm H X := by
  apply ContinuousLinearMap.ext
  intro v
  change H (X v) - (h:ℂ) • X (X v) - X (H v - (h:ℂ) • X v) = H (X v) - X (H v)
  rw [map_sub, map_smul]
  abel

/-- Reversing the field controls the longitudinal fluctuations of the
state selected by the positive field. -/
theorem SignSymmetry.parallel_moment (hs : SignSymmetry H X) (hx : X.toLinearMap.IsSymmetric)
    (g : Ground (field H X h) E ψ) (hh : 0 < h) :
    4*h*‖X ψ‖^4 ≤ expval X ψ *
      (expval (comm X (comm H X)) ψ + 4*h*expval X (X ψ)) := by
  let B := above (field H X h) E
  have he : 2*expval B (X ψ) = expval (comm X (comm H X)) ψ := by
    rw [show B = _ from rfl, above_form, ← double_commutator _ _ _ _ g.symmetric hx g.eigen,
      field_parallel]
  have hz : B ψ = 0 := by simpa using! g.above_zero 1
  have hd : discrim (expval B (X ψ) + 2*h*expval X (X ψ))
      (4*h*‖X ψ‖^2) (2*h*expval X ψ) ≤ 0 := by
    apply discrim_le_zero
    intro s
    have hr := hs.reverse g (trial ψ (X ψ) s)
    have hp : 0 ≤ expval B (trial ψ (X ψ) s) + 2*h*expval X (trial ψ (X ψ) s) := by
      rw [field_form] at hr
      rw [show B = _ from rfl, above_form, field_form]
      linarith only [hr]
    have hB : B.toLinearMap.IsSymmetric := above_symmetric g.symmetric E
    rw [trial_form hB, trial_form hx, norm_square, hz, inner_zero_right,
      show expval B ψ = 0 by simp [expval,hz], Complex.zero_re] at hp
    linarith only [hp]
  rw [← he]
  unfold discrim at hd
  apply (mul_le_mul_iff_of_pos_left hh).mp
  linarith only [hd]

end General

variable {N : ℕ} {K : Op N} {e h a : ℝ} {ψ : Space N}

theorem x_double (hk : Rotational K) (a : ℝ) (ψ : Space N) :
    expval (comm (jx N) (comm (system K a) (jx N))) ψ =
      2*a*(‖jy N ψ‖^2 - ‖jz N ψ‖^2) := by
  rw [ChargeTorque.double hk]
  change (inner ℂ ψ (((2*a:ℝ):ℂ) • (jy N (jy N ψ)-jz N (jz N ψ)))).re = _
  rw [inner_smul_right, Complex.re_ofReal_mul, inner_sub_right, Complex.sub_re]
  rw [← expval_square (y_symmetric N), ← expval_square (z_symmetric N)]
  rfl

theorem planar_moments (hk : Rotational K) (g : Ground (field (system K a) (jx N) h) e ψ)
    (ha : 0 ≤ a) (hh : 0 < h) :
    let M := expval (jx N) ψ
    let X := ‖jx N ψ‖^2
    let W := ‖jy N ψ‖^2
    0 ≤ M ∧ 2*h*X^2 ≤ M*(a*W+h*N*X) ∧ 4*h*W^2 ≤ M*(2*a*X+h*M) := by
  have hc := charge hk a
  have hs := spin_sign hc
  have hM := hs.mean_nonneg g hh
  have hv := mul_nonneg ha (sq_nonneg ‖jz N ψ‖)
  refine ⟨hM, ?_, ?_⟩
  · have ht := hs.parallel_moment (x_symmetric N) g hh
    rw [x_double hk] at ht
    have h₃ := (form_bound (jx N) (jx N ψ)).trans
      (mul_le_mul_of_nonneg_right (jx_norm N) (sq_nonneg _))
    linarith only [ht, mul_le_mul_of_nonneg_left hv hM,
      mul_le_mul_of_nonneg_left h₃ (mul_nonneg hh.le hM)]
  · have ht := conjugate_moment hc g hh
    rw [y_double hk] at ht
    linarith only [ht, mul_le_mul_of_nonneg_left hv hM]

/-- The two sum rules bound W even when the mean M is small. -/
theorem close_planar {n X W M : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) (hh : 0 < h)
    (hM : 0 ≤ M) (hW : 0 ≤ W) (hx : 2*h*X^2 ≤ M*(a*W+h*n*X)) (hy : 4*h*W^2 ≤ M*(2*a*X+h*M)) :
    h*W ≤ M*Real.sqrt (h^2+a*h*n+a^2) := by
  have ht : 2*h*a*M*X ≤ a*h*n*M^2 + a^2*M^2 + a*h*M*W := by
    rcases le_total X (n*M/2) with hlo|h'
    · linarith only [mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2*h*a*M),
        (by positivity : 0 ≤ a*h*M*W),sq_nonneg (a*M)]
    have he : h*(X-n*M/2)^2 ≤ a*M*W := by
      linarith only [hx, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h' 2) hh.le]
    linarith only [mul_le_mul_of_nonneg_left he hh.le, sq_nonneg (a*M-h*(X-n*M/2))]
  have hu : a*h*M*W ≤ ((a*M)^2+(h*W)^2)/2 := by linarith only [sq_nonneg (a*M-h*W)]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow M, Real.sq_sqrt (by positivity)]
  linarith only [ht,hu,mul_le_mul_of_nonneg_left hy hh.le,sq_nonneg (a*M),
    sq_nonneg (h*M),mul_nonneg (by positivity : 0 ≤ a*h*n) (sq_nonneg M)]

def momentScale (N : ℕ) (a h : ℝ) : ℝ := Real.sqrt (h^2+a*h*N+a^2)

theorem y_moment_sharp (hk : Rotational K) (g : Ground (field (system K a) (jx N) h) e ψ)
    (ha : 0 ≤ a) (hh : 0 < h) :
    h*‖jy N ψ‖^2 ≤ expval (jx N) ψ * momentScale N a h := by
  obtain ⟨hM,hx,hy⟩ := planar_moments hk g ha hh
  exact close_planar (Nat.cast_nonneg N) ha hh hM (sq_nonneg _) hx hy

end Squeezing.FieldGround

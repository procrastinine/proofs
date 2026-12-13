module

public import Squeezing.FieldGroundBlocks
public import Squeezing.FieldGroundLower

@[expose] public section

/-!
# A uniform charge bound for all rotational magnets

On a fixed energy subspace of K the virial identity has a positive
correction equal to a multiple of the variance of Q². This gives two
bounds on the charge moment, one proportional to the actual mean
spin and a second that stays small when the field is small. Both
estimates extend through degeneracies between distinct subspaces.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture ChargeTorque
open scoped InnerProductSpace

variable {N : ℕ} {K : Op N} {e k h a : ℝ} {ψ : Space N}

theorem field_commutes (hk : Rotational K) (a h : ℝ) :
    Commute K (field (system K a) (jx N) h) := by
  have hQ := (HybridQuench.commute_scalar (hk.z.symm.pow_left 2) (a:ℂ)).symm
  have hX := (HybridQuench.commute_scalar hk.x.symm (h:ℂ)).symm
  exact ((Commute.refl K).add_right hQ).sub_right hX

/-- The variance of Q² is retained explicitly. -/
theorem sector_virial (hk : Rotational K) (g : Ground (field (system K a) (jx N) h) e ψ)
    (he : K ψ = (k:ℂ) • ψ) (ha : 0 ≤ a) :
    let M := expval (jx N) ψ
    h * (h+2*a*M) * ‖jz N ψ‖^2 + 2*a^2*(‖jz N (jz N ψ)‖^2 - ‖jz N ψ‖^4) ≤
      h^2*‖jy N ψ‖^2 + a*h*M/2 := by
  have heq : K (jz N ψ) = (k:ℂ) • jz N ψ := by
    have hc : K (jz N ψ) = jz N (K ψ) := congrArg (fun A : Op N => A ψ) hk.z.eq
    rw [hc,he,map_smul]
  have hE : k*‖jz N ψ‖^2 = expval K (jz N ψ) := by
    rw [expval, heq, inner_smul_right, Complex.re_ofReal_mul, norm_square]
  have hv := virial_bound_local hk g hE.le ha
  have hs := g.mean
  rw [field_form, system_energy, HybridGibbs.level_expval _ _ _ g.unit he] at hs
  rw [←hs] at hv
  linarith only [hv]

theorem sector_moment (hk : Rotational K) (g : Ground (field (system K a) (jx N) h) e ψ)
    (he : K ψ = (k:ℂ) • ψ) (ha : 0 ≤ a) (hh : 0 < h) :
    (h + 2*a*expval (jx N) ψ)*‖jz N ψ‖^2 ≤ expval (jx N) ψ * (momentScale N a h + a/2) := by
  have hV : ‖jz N ψ‖^4 ≤ ‖jz N (jz N ψ)‖^2 := by
    have ht := mean_le_norm ((jz N)^2) g.unit
    rw [z_square N, abs_of_nonneg (sq_nonneg _)] at ht
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) ht 2
  have hv := sector_virial hk g he ha
  have hy := y_moment_sharp hk g ha hh
  apply (mul_le_mul_iff_of_pos_left hh).mp
  linarith only [hv, mul_le_mul_of_nonneg_left hy hh.le,
    mul_le_mul_of_nonneg_left hV (sq_nonneg a)]

/-- Bounds both for vanishing contrast and for vanishing field. -/
theorem axial_bounds (hk : Rotational K) (g : Ground (field (system K a) (jx N) h) e ψ)
    (ha : 0 ≤ a) (hh : 0 < h) :
    let M := expval (jx N) ψ
    let S := momentScale N a h
    h*‖jz N ψ‖^2 ≤ M*(S + a/2) ∧
    2*(h + a*N)*‖jz N ψ‖^2 ≤ N*(S + a/2) := by
  let B := momentScale N a h + a/2
  have hb : 0 ≤ B := by unfold B momentScale; positivity
  have hs := spin_sign (charge hk a)
  have hh' : 0 < 2*(h+a*N) := by positivity
  constructor
  · suffices hu : ‖jz N ψ‖^2 ≤ 0 + (B/h)*expval (jx N) ψ by
      rw [zero_add, div_mul_eq_mul_div, le_div_iff₀ hh] at hu
      unfold B at hu
      linarith only [hu]
    apply sector_lift hk.symmetric (field_commutes hk a h) hk.z hk.x g
    intro t v gv ht
    have hv := sector_moment hk gv ht ha hh
    rw [zero_add, div_mul_eq_mul_div, le_div_iff₀ hh]
    unfold B
    linarith only [hv, mul_nonneg (mul_nonneg ha (hs.mean_nonneg gv hh)) (sq_nonneg ‖jz N v‖)]
  · suffices hu : ‖jz N ψ‖^2 ≤ (N*B)/(2*(h+a*N)) + 0*expval (jx N) ψ by
      rw [zero_mul,add_zero,le_div_iff₀ hh'] at hu
      rwa [mul_comm] at hu
    apply sector_lift hk.symmetric (field_commutes hk a h) hk.z hk.x g
    intro t v gv ht
    have hv := sector_moment hk gv ht ha hh
    have hm := hs.mean_nonneg gv hh
    have hx := (abs_le.mp (mean_magnitude v gv.unit)).2
    have hp : 0 < h+2*a*expval (jx N) v := by positivity
    rw [zero_mul, add_zero, le_div_iff₀ hh']
    apply (mul_le_mul_iff_of_pos_left hp).mp
    change _ ≤ expval (jx N) v * B at hv
    linarith only [mul_le_mul_of_nonneg_right hv hh'.le,
      mul_le_mul_of_nonneg_right hx (mul_nonneg hh.le hb)]

end Squeezing.FieldGround

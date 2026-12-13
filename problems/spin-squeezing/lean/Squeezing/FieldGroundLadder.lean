module

public import Squeezing.FieldGroundScale

@[expose] public section

/-!
# An energy penalty for spin fluctuations about the field

A raising operator for X lowers the energy of K−hX by h. Subtracting a
small multiple of its intensity from the Hamiltonian leaves the lowest
energy unchanged. This gives a bound on the combined transverse moments
in arbitrary states in terms of their excess energy.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture ChargeTorque Filter Axial
open scoped InnerProductSpace Topology

variable {N : ℕ} {K Q R D : Op N} {E h L r : ℝ}

theorem ladder_cost (l : Ladder Q R D) (hk : K.toLinearMap.IsSymmetric) (hc : Commute K R)
    (hq : ‖Q‖ ≤ L) (hr : 0 ≤ r) (hh : 2*r*L < h)
    (hE : ∀ v, E*‖v‖^2 ≤ expval (field K Q h) v) (v : Space N) :
    r*‖R v‖^2 ≤ expval (field K Q h) v - E*‖v‖^2 := by
  let H := field K Q h
  let B := field H (D*R) r
  have hH : H.toLinearMap.IsSymmetric :=
    hk.sub (LinearMap.IsSymmetric.smul (Complex.conj_ofReal h) l.symmetric)
  have hB : B.toLinearMap.IsSymmetric :=
    hH.sub (LinearMap.IsSymmetric.smul (Complex.conj_ofReal r) l.intensity_symm)
  obtain ⟨e,g,hg⟩ := ground_exists hB
  have ht : comm B R g = (r:ℂ) • (Q (R g) + Q (R g)) - (h:ℂ) • R g := by
    have he : K (R g) = R (K g) := congrArg (fun A : Op N => A g) hc.eq
    change K (R g) - (h:ℂ) • Q (R g) - (r:ℂ) • D (R (R g)) -
      R (K g - (h:ℂ) • Q g - (r:ℂ) • D (R g)) = _
    rw [map_sub, map_sub, map_smul, map_smul, he, l.bracket_apply, l.raise_apply g,
      smul_add, smul_add]
    abel
  have hz : R g = 0 := by
    have he : 0 ≤ expval (above B e) (R g) := by
      rw [above_form]
      exact sub_nonneg.mpr (hg.minimum _)
    rw [expval, transition hg, ht, inner_sub_right, inner_smul_right, inner_smul_right,
      Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, norm_square,
      inner_add_right, Complex.add_re] at he
    have hQ := (form_bound Q (R g)).trans (mul_le_mul_of_nonneg_right hq (sq_nonneg _))
    unfold expval at hQ
    by_contra hne
    linarith only [he, mul_le_mul_of_nonneg_left hQ hr,
      mul_lt_mul_of_pos_right hh (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))]
  have he : E ≤ e := by
    have h₁ := hE g
    rw [hg.unit, one_pow, mul_one] at h₁
    have h₂ := hg.mean
    change expval (field (field K Q h) (D*R) r) g = e at h₂
    rw [field_form] at h₂
    have h₃ : expval (D*R) g = 0 := by
      change (inner ℂ g (D (R g))).re = 0
      simp [hz]
    rw [h₃,mul_zero,sub_zero] at h₂
    exact h₁.trans_eq h₂
  have h₁ := hg.minimum v
  change _ ≤ expval (field (field K Q h) (D*R) r) v at h₁
  rw [field_form, show expval (D*R) v = ‖R v‖^2 by
    change (inner ℂ v (D (R v))).re = _
    rw [←l.adjoint, norm_square]] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_right he (sq_nonneg ‖v‖)]

theorem ladder_bound (l : Ladder Q R D) (hk : K.toLinearMap.IsSymmetric) (hc : Commute K R)
    (hq : ‖Q‖ ≤ L) (hh : 0 < h) (hE : ∀ v, E*‖v‖^2 ≤ expval (field K Q h) v)
    (v : Space N) :
    h*‖R v‖^2 ≤ 2*L*(expval (field K Q h) v - E*‖v‖^2) := by
  let b := expval (field K Q h) v - E*‖v‖^2
  have lim : Tendsto (fun x : ℝ => x*b) (𝓝[>] (2*L)) (𝓝 (2*L*b)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.mul continuous_const).tendsto _)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 2*L < x := hx
  have hx₀ : 0 < x := (by linarith [norm_nonneg Q] : 0 ≤ 2*L).trans_lt hx'
  have h₁ : 2*(h/x)*L < h := by field_simp; linarith
  have h₂ := ladder_cost l hk hc hq (by positivity : 0 ≤ h/x) h₁ hE v
  rw [div_mul_eq_mul_div,div_le_iff₀ hx₀] at h₂
  exact h₂.trans_eq (mul_comm _ _)

theorem raise_x_norm (v : Space N) :
    ‖(jy N + Complex.I • jz N) v‖^2 =
      ‖jy N v‖^2 + ‖jz N v‖^2 - expval (jx N) v := by
  have hc : jy N (jz N v) - jz N (jy N v) = Complex.I • jx N v :=
    congrArg (fun A : Op N => A v) (spin_algebra N).2.1
  have hy : inner ℂ v (jy N (jz N v)) = inner ℂ (jy N v) (jz N v) := (y_symmetric N _ _).symm
  have hz : inner ℂ v (jz N (jy N v)) = inner ℂ (jz N v) (jy N v) := (z_symmetric N _ _).symm
  have h := congrArg (fun w => (inner ℂ v w).im) hc
  rw [inner_sub_right, hy, hz, ← inner_conj_symm (𝕜 := ℂ) (jz N v) (jy N v),
    inner_smul_right, Complex.sub_im, Complex.conj_im, Complex.I_mul_im] at h
  change ‖jy N v + Complex.I • jz N v‖^2 = _
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, Complex.norm_I, one_mul, inner_smul_right,
    RCLike.re_to_complex, Complex.I_mul_re, expval]
  linarith only [h]

/-- This inequality applies to arbitrary trial vectors. Only K and
the comparison field have to be rotationally compatible. -/
theorem transverse_energy (hk : Rotational K) (hh : 0 < h)
    (hE : ∀ v, E*‖v‖^2 ≤ expval (field K (jx N) h) v) (v : Space N) :
    h*(‖jy N v‖^2 + ‖jz N v‖^2 - expval (jx N) v) ≤
      N*(expval (field K (jx N) h) v - E*‖v‖^2) := by
  obtain ⟨hxy,hyq,hqx⟩ := spin_algebra N
  have hl := Ladder.of_spin _ _ _ (y_symmetric N) (z_symmetric N) (x_symmetric N) hyq hqx hxy
  have hc := hk.y.add_right (HybridQuench.commute_scalar hk.z.symm Complex.I).symm
  have ht := ladder_bound hl hk.symmetric hc (jx_norm N) hh hE v
  rw [raise_x_norm] at ht
  linarith only [ht]

end Squeezing.FieldGround

module

public import Squeezing.FieldGroundParity

@[expose] public section

/-!
# A field with a common component and inhomogeneous transverse components

Consider a rotationally invariant magnet with a quadratic charge
penalty. The direction of the polarizing field may vary between sites.
The argument below uses two commutator identities for this field, one
with the charge and one with the uniform conjugate spin. They allow the
charge moment to be estimated at a crossing of field energy levels.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture ChargeTorque
open scoped InnerProductSpace

variable {N : ℕ} {K Z : Op N} {a h c δ e E m : ℝ} {ψ g : Space N}

/-- The polarizing observable Z has the same charge frequency as X,
and its component along X is uniform as tested by the bracket with Y. -/
structure Pattern (Z : Op N) (c δ : ℝ) : Prop where
  symmetric : Z.toLinearMap.IsSymmetric
  frequency : comm (jz N) (comm (jz N) Z) = Z
  bracket : Z*jy N - jy N*Z = ((c:ℂ)*Complex.I) • jz N
  norm : ‖Z‖ ≤ N/2
  close : ‖Z - jx N‖ ≤ δ*N
  upper : c ≤ 1

variable (hz : Pattern Z c δ)
include hz

theorem Pattern.charge_energy (hk : Rotational K)
    (gs : Ground (field (system K a) Z h) e ψ) :
    2*expval (above (field (system K a) Z h) e) (jz N ψ) = h*expval Z ψ := by
  rw [above_form, ← double_commutator _ _ _ _ gs.symmetric (z_symmetric N) gs.eigen,
    charge_commutator h (charge hk a) hz.frequency]
  change (inner ℂ ψ ((h:ℂ) • Z ψ)).re = _
  rw [inner_smul_right, Complex.re_ofReal_mul]
  rfl

theorem Pattern.commutator (K : Op N) (h : ℝ) (v : Space N) :
    comm (field K Z h) (jy N) v =
      comm K (jy N) v - ((h:ℂ)*(c:ℂ)*Complex.I) • jz N v := by
  have hr : Z (jy N v) - jy N (Z v) = ((c:ℂ)*Complex.I) • jz N v :=
    congrArg (fun A : Op N => A v) hz.bracket
  change K (jy N v) - (h:ℂ) • Z (jy N v) - jy N (K v - (h:ℂ) • Z v) =
    K (jy N v) - jy N (K v) - ((h:ℂ)*(c:ℂ)*Complex.I) • jz N v
  rw [map_sub, map_smul, mul_assoc, ←smul_smul, ←hr, smul_sub]
  abel

theorem Pattern.y_energy (hk : Rotational K)
    (gs : Ground (field (system K a) Z h) e ψ) :
    2*expval (above (field (system K a) Z h) e) (jy N ψ) =
      2*a*(‖jx N ψ‖^2-‖jz N ψ‖^2) + h*c*expval (jx N) ψ := by
  have hy : jy N (jz N ψ) - jz N (jy N ψ) = Complex.I • jx N ψ :=
    congrArg (fun A : Op N => A ψ) (spin_algebra N).2.1
  have hd : comm (jy N) (comm (field (system K a) Z h) (jy N)) ψ =
      comm (jy N) (comm (system K a) (jy N)) ψ + ((h*c:ℝ):ℂ) • jx N ψ := by
    change jy N (comm (field (system K a) Z h) (jy N) ψ) - comm (field (system K a) Z h) (jy N) (jy N ψ) =
      jy N (comm (system K a) (jy N) ψ) - comm (system K a) (jy N) (jy N ψ) + _
    rw [hz.commutator, hz.commutator, map_sub, map_smul, Complex.ofReal_mul,
      sub_eq_iff_eq_add.mp hy, smul_add, smul_smul _ Complex.I, mul_assoc _ Complex.I Complex.I,
      Complex.I_mul_I, mul_neg_one, neg_smul]
    abel
  rw [above_form, ← double_commutator _ _ _ _ gs.symmetric (y_symmetric N) gs.eigen,
    ← y_double hk a ψ, expval, hd, inner_add_right, Complex.add_re,
    inner_smul_right, Complex.re_ofReal_mul]
  rfl

theorem Pattern.y_transition (hk : Rotational K)
    (gs : Ground (field (system K a) Z h) e ψ) :
    above (field (system K a) Z h) e (Complex.I • jy N ψ) =
      (a:ℂ) • (jz N (jx N ψ) + jx N (jz N ψ)) + ((h*c:ℝ):ℂ) • jz N ψ := by
  have hy : jz N*jy N - jy N*jz N = Complex.I • (-jx N) := by
    have h : jy N*jz N - jz N*jy N = Complex.I • jx N := (spin_algebra N).2.1
    rw [smul_neg, ←h]
    abel
  have hx : comm (system K a) (jy N) =
      -(((a:ℂ)*Complex.I) • (jz N*jx N+jx N*jz N)) := by
    change (K + (a:ℂ) • (jz N)^2)*jy N - jy N*(K + (a:ℂ) • (jz N)^2) = _
    rw [ChargeTorque.first K (jy N) (-jx N) (jz N) a hk.y hy]
    apply ContinuousLinearMap.ext
    intro v
    change ((a:ℂ)*Complex.I) • (jz N (-(jx N v)) + -(jx N (jz N v))) =
      -(((a:ℂ)*Complex.I) • (jz N (jx N v) + jx N (jz N v)))
    rw [map_neg, ←neg_add, smul_neg]
  rw [map_smul, transition gs, hz.commutator, hx]
  let w := jz N (jx N ψ) + jx N (jz N ψ)
  change Complex.I • (-(((a:ℂ)*Complex.I) • w) - ((h:ℂ)*(c:ℂ)*Complex.I) • jz N ψ) =
    (a:ℂ) • w + ((h*c:ℝ):ℂ) • jz N ψ
  rw [smul_sub, smul_neg, smul_smul, smul_smul, mul_left_comm Complex.I,
    mul_left_comm Complex.I, Complex.I_mul_I, Complex.ofReal_mul, mul_neg_one, mul_neg_one,
    neg_smul, neg_smul]
  abel

theorem Pattern.virial (hk : Rotational K)
    (gs : Ground (field (system K a) Z h) e ψ) :
    (inner ℂ (Complex.I • jy N ψ)
      (above (field (system K a) Z h) e (jz N ψ))).re =
      h*c*‖jz N ψ‖^2 + a*(2*expval (jx N) (jz N ψ) + expval (jx N) ψ/2) := by
  have hs : inner ℂ (above (field (system K a) Z h) e (Complex.I • jy N ψ))
      (jz N ψ) = inner ℂ (Complex.I • jy N ψ)
      (above (field (system K a) Z h) e (jz N ψ)) :=
    above_symmetric gs.symmetric e _ _
  have hr : (inner ℂ (jx N (jz N ψ)) (jz N ψ)).re = expval (jx N) (jz N ψ) :=
    inner_re_symm (𝕜 := ℂ) _ _
  rw [←hs, hz.y_transition hk gs, inner_add_left, inner_smul_left, inner_smul_left,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, inner_add_left, Complex.add_re, charge_sandwich, hr, norm_square]
  ring

theorem Pattern.cauchy (hk : Rotational K)
    (gs : Ground (field (system K a) Z h) e ψ) (ha : 0 ≤ a) (hh : 0 < h)
    (hc : 0 ≤ c) :
    h*c*‖jz N ψ‖^2 + a*(2*expval (jx N) (jz N ψ) + expval (jx N) ψ/2) ≤
      N*(h+a*N)*ratio N a h/4 := by
  let D := above (field (system K a) Z h) e
  have hp (v : Space N) : 0 ≤ expval D v := by
    rw [show D = _ from rfl, above_form]
    exact sub_nonneg.mpr (gs.minimum _)
  have hM : expval Z ψ ≤ N/2 := by
    have hb := form_bound Z ψ
    rw [gs.unit,one_pow,mul_one] at hb
    exact hb.trans hz.norm
  have hq : expval D (jz N ψ) ≤ h*N/4 := by
    unfold D
    linarith only [hz.charge_energy hk gs, mul_le_mul_of_nonneg_left hM hh.le]
  have hy : expval D (Complex.I • jy N ψ) ≤ (h+a*N)*N/4 := by
    rw [complex_scaled_form,Complex.norm_I,one_pow,one_mul]
    have hX := (abs_le.mp (mean_magnitude ψ gs.unit)).2
    have hcb : c*expval (jx N) ψ ≤ N/2 := by
      linarith only [mul_le_mul_of_nonneg_left hX hc, mul_le_mul_of_nonneg_right hz.upper
        (Nat.cast_nonneg N)]
    have hP := pow_le_pow_left₀ (norm_nonneg _) (x_norm gs.unit) 2
    unfold D
    linarith only [hz.y_energy hk gs,mul_le_mul_of_nonneg_left hP ha,
      mul_nonneg ha (sq_nonneg ‖jz N ψ‖),mul_le_mul_of_nonneg_left hcb hh.le]
  rw [← hz.virial hk gs]
  refine le_trans (form_cauchy (above_symmetric gs.symmetric e) hp _ _) ?_
  have ht := ratio_pos N ha hh
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow,Real.sq_sqrt (hp _),Real.sq_sqrt (hp _)]
  refine (mul_le_mul hy hq (hp _) (by positivity)).trans_eq ?_
  rw [div_pow,mul_pow, mul_pow]
  linarith only [congrArg (fun s : ℝ => s * (h+a*N) * N ^ 2) (ratio_sq N ha hh)]

theorem Pattern.deviation (v : Space N) :
    |expval Z v-expval (jx N) v| ≤ δ*N*‖v‖^2 := by
  have ht := (abs_form_bound (Z-jx N) v).trans
    (mul_le_mul_of_nonneg_right hz.close (sq_nonneg ‖v‖))
  simpa only [expval,sub_apply,inner_sub_right,Complex.sub_re] using ht

/-- The actual field gain controls the sign of the mixed term, including
in charge-weighted states. This avoids any appeal to a spectral gap. -/
theorem Pattern.sandwich (hk : Rotational K) (g₀ : Ground K E g)
    (gs : Ground (field (system K a) Z h) e ψ) (ha : 0 ≤ a) (hh : 0 < h)
    (hd : 2*δ ≤ m) (hgap : m*h*N ≤ E-e) :
    m*N*‖jz N ψ‖^2 ≤ 2*expval (jx N) (jz N ψ) + N/2 := by
  have hM : expval Z ψ ≤ N/2 := by
    have hb := form_bound Z ψ
    rw [gs.unit,one_pow,mul_one] at hb
    exact hb.trans hz.norm
  have ht := hz.charge_energy hk gs
  rw [above_form,field_form,system_energy] at ht
  have hu : m*N*‖jz N ψ‖^2 ≤ expval Z (jz N ψ) + N/4 := by
    apply (mul_le_mul_iff_of_pos_left hh).mp
    linarith only [ht, g₀.minimum (jz N ψ), mul_nonneg ha (sq_nonneg ‖jz N (jz N ψ)‖),
      mul_le_mul_of_nonneg_right hgap (sq_nonneg ‖jz N ψ‖),
      mul_le_mul_of_nonneg_left hM hh.le]
  linarith only [hu,(abs_le.mp (hz.deviation (jz N ψ))).2,
    mul_le_mul_of_nonneg_right hd (show 0 ≤ N*‖jz N ψ‖^2 by positivity)]

theorem Pattern.axial (hk : Rotational K) (g₀ : Ground K E g)
    (gs : Ground (field (system K a) Z h) e ψ) (ha : 0 ≤ a) (hh : 0 < h)
    (hm : 0 < m) (hd : 2*δ ≤ m) (hc : m ≤ c) (hgap : m*h*N ≤ E-e) :
    4*m*‖jz N ψ‖^2 ≤ N*ratio N a h+3 := by
  have h₁ := hz.sandwich hk g₀ gs ha hh hd hgap
  have h₂ := hz.cauchy hk gs ha hh (hm.le.trans hc)
  apply (mul_le_mul_iff_of_pos_left (show 0 < h+a*N by positivity)).mp
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ ha, hh,
    mul_le_mul_of_nonneg_left (abs_le.mp (mean_magnitude ψ gs.unit)).1 ha,
    mul_le_mul_of_nonneg_right hc (show 0 ≤ h*‖jz N ψ‖^2 by positivity)]

/-- A single trial of bounded cost in the charge penalty selects a
field response over the entire range above the indicated threshold. -/
theorem Pattern.response {d : ℝ} {v : Space N} (hk : Rotational K) (g₀ : Ground K E g)
    (gs : Ground (field (system K a) Z h) e ψ) (ha : 0 ≤ a) (hh : 0 < h)
    (hm : 0 < m) (hd : 2*δ ≤ m) (hc : m ≤ c)
    (hu : ‖v‖ = 1) (hv : expval (system K a) v - E ≤ d*a)
    (hx : 2*m*N ≤ expval (jx N) v) (hs : 2*d*a ≤ m*h*N) :
    m*N ≤ expval Z ψ ∧ 4*m*‖jz N ψ‖^2 ≤ N*ratio N a h+3 := by
  have ht := gs.minimum v
  rw [hu,one_pow,mul_one,field_form] at ht
  have hdev := (abs_le.mp (hz.deviation v)).1
  rw [hu,one_pow,mul_one] at hdev
  have hfield : m*h*N ≤ E-e := by
    have hx' : 3*m*N ≤ 2*expval Z v := by
      linarith only [hx,hdev,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg N)]
    linarith only [ht,hv,hs,mul_le_mul_of_nonneg_left hx' hh.le]
  refine ⟨?_,hz.axial hk g₀ gs ha hh hm hd hc hfield⟩
  have hl := g₀.minimum ψ
  rw [gs.unit,one_pow,mul_one] at hl
  have he := gs.mean
  rw [field_form,system_energy] at he
  apply (mul_le_mul_iff_of_pos_left hh).mp
  linarith only [hl,he,hfield,mul_nonneg ha (sq_nonneg ‖jz N ψ‖)]

theorem Pattern.central {q : ℝ} (hk : Rotational K) (g₀ : Ground K E g)
    (hg : jz N g = (q:ℂ) • g) (hq : |q| ≤ 1/2)
    (gs : Ground (field (system K a) Z h) e ψ)
    (hn : 0 < (N:ℝ)) (ha : 0 ≤ a) (hh : 0 < h)
    (hm : 0 < m) (hd : 2*δ ≤ m) (hc : m ≤ c)
    (ho : (2*m*N)^2 ≤ ‖jx N g‖^2) (hs : 6*a ≤ m*h*N) :
    m*N ≤ expval Z ψ ∧ 4*m*‖jz N ψ‖^2 ≤ N*ratio N a h+3 := by
  have hx := le_of_sq_le_sq ho (norm_nonneg _)
  have hp := (show 0 < 2*m*N by positivity).trans_le hx
  obtain ⟨hu,hw⟩ := balanced_moments hg g₀.unit hp
  apply hz.response (d:=3) hk g₀ gs ha hh hm hd hc hu _ (hx.trans_eq hw.symm)
    (by linarith only [hs])
  rw [system_energy,HybridGibbs.level_expval _ _ _ hu (balanced_preserves_energy hk g₀.eigen)]
  have hz' : ‖jz N (balanced g)‖ ≤ 3/2 :=
    (balanced_charge_norm hg g₀.unit hp).trans (by linarith only [hq])
  have hz'' := pow_le_pow_left₀ (norm_nonneg _) hz' 2
  linarith only [mul_le_mul_of_nonneg_left hz'' ha,ha]

end Squeezing.FieldGround

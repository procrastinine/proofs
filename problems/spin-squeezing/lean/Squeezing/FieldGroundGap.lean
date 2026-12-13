module

public import Squeezing.FieldGroundLower
public import Squeezing.FieldGroundReflection

@[expose] public section

/-!
# A square-root lower bound in a gapped field

For a spin-reversal symmetric magnet, a gap at least as large as the
applied field bounds the axial moment. If the double commutator with the
conjugate spin is extensive, every squared Wineland parameter is at
least a constant times the square root of the field.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture Parity
open scoped InnerProductSpace

variable {N : ℕ} {H : Op N} {ψ : Space N} {E h Δ K q : ℝ}

theorem aligned_floor (hy : expval (jy N) ψ = 0) (hz : expval (jz N) ψ = 0)
    (hw : squeezeWitness ψ q) :
    N ≤ 4*q*(‖jy N ψ‖^2+‖jz N ψ‖^2) := by
  have hm := hw.1
  have h := (readout_cost hw).2
  simp only [hy,hz,zero_pow (by decide : 2 ≠ 0),add_zero] at hm h
  apply (mul_le_mul_iff_of_pos_right hm).mp
  linarith only [h]

theorem field_centered (g : Ground (field H (jx N) h) E ψ)
    (hp : ∀ w, allX N (H w) = H (allX N w)) (hΔ : 0 < Δ)
    (gap : Gap (field H (jx N) h) E ψ Δ) :
    inner ℂ ψ (jy N ψ) = 0 ∧ inner ℂ ψ (jz N ψ) = 0 := by
  have hs : ∀ w, allX N (field H (jx N) h w) = field H (jx N) h (allX N w) := by
    intro w
    simp only [field, sub_apply, smul_apply, map_sub, map_smul, hp, allX_jx]
  have h₀ (v w : ℝ) : inner ℂ ψ (transverse N v w ψ) = 0 :=
    odd_centered g hΔ gap (allX N) hs (allX_transverse v w)
  refine ⟨h₀ 1 0, ?_⟩
  rw [← PathQuench.transverse_z]
  exact h₀ 0 1

theorem gap_noise (g : Ground (field H (jx N) h) E ψ)
    (hc : Commute H (jz N)) (hh : 0 < h) (hΔ : h ≤ Δ)
    (gap : Gap (field H (jx N) h) E ψ Δ) (hz : inner ℂ ψ (jz N ψ) = 0) :
    ‖jz N ψ‖^2 ≤ expval (jx N) ψ/2 := by
  have h₁ := gap (jz N ψ) hz
  have h₂ := charge_energy hc g
  apply (mul_le_mul_iff_of_pos_left hh).mp
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hΔ (sq_nonneg ‖jz N ψ‖)]

theorem y_bound (g : Ground (field H (jx N) h) E ψ)
    (hc : Commute H (jz N)) (hh : 0 < h) (ht : h ≤ 1) (hK : 0 ≤ K)
    (hcY : expval (comm (jy N) (comm H (jy N))) ψ ≤ K*N) :
    Real.sqrt h * ‖jy N ψ‖^2 ≤ N * Real.sqrt (K+1) := by
  have hx := (abs_le.mp (mean_magnitude ψ g.unit)).2
  have hx0 : 0 ≤ expval (jx N) ψ := by
    have h := charge_energy hc g
    rw [above_form] at h
    exact nonneg_of_mul_nonneg_right (h ▸ mul_nonneg (by norm_num)
      (sub_nonneg.mpr (g.minimum (jz N ψ)))) hh
  have hx' : expval (jx N) ψ ≤ N := by linarith
  have hW := conjugate_moment hc g hh
  have hb : expval (comm (jy N) (comm H (jy N))) ψ + h*expval (jx N) ψ ≤ (K+1)*N := by
    linarith only [hcY, mul_le_mul ht hx' hx0 zero_le_one]
  have ht' := (mul_le_mul_of_nonneg_left hb hx0).trans
    (mul_le_mul_of_nonneg_right hx' (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow, Real.sq_sqrt hh.le, mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [hW,ht',show 0 ≤ h*‖jy N ψ‖^4 by positivity]

/-- The bound holds for every direction accepted by the full witness
definition. It is independent of the susceptibility upper bound. -/
theorem gap_floor (g : Ground (field H (jx N) h) E ψ)
    (hc : Commute H (jz N)) (hp : ∀ w, allX N (H w) = H (allX N w))
    (hN : 0 < N) (hh : 0 < h) (ht : h ≤ 1) (hΔ : h ≤ Δ)
    (gap : Gap (field H (jx N) h) E ψ Δ) (hK : 0 ≤ K)
    (hcY : expval (comm (jy N) (comm H (jy N))) ψ ≤ K*N)
    (hw : squeezeWitness ψ q) :
    Real.sqrt h / (4*Real.sqrt (K+1)+1) ≤ q := by
  obtain ⟨hy,hz⟩ := field_centered g hp (hh.trans_le hΔ) gap
  have hl := aligned_floor (congrArg Complex.re hy) (congrArg Complex.re hz) hw
  have hq := (readout_cost hw).1
  have hv := gap_noise g hc hh hΔ gap hz
  have hY := y_bound g hc hh ht hK hcY
  have hZ : Real.sqrt h * ‖jz N ψ‖^2 ≤ N/4 := by
    have hs : Real.sqrt h ≤ 1 := by simpa using! Real.sqrt_le_sqrt ht
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg ‖jz N ψ‖), hv,
      (abs_le.mp (mean_magnitude ψ g.unit)).2]
  apply (div_le_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_of_pos_left (by exact_mod_cast hN : 0 < (N:ℝ))).mp
  linarith only [mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg h),
    mul_le_mul_of_nonneg_left hY hq, mul_le_mul_of_nonneg_left hZ hq]

end Squeezing.FieldGround

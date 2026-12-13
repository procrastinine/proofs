module

public import Squeezing.FieldGroundEnergy
public import Squeezing.FieldGroundWindowScale

@[expose] public section

/-!
# Comparing a general magnet with a rotational one

A quadratic lower and upper bound on the energy suffices. In particular,
the actual Hamiltonian need not commute with the charge or with the
comparison Hamiltonian. At target p the comparison may have an additive
error of order a N p.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture ChargeTorque
open scoped InnerProductSpace

variable {N : ℕ} {H K : Op N} {a p C h E e : ℝ} {ψ v : Space N}

/-- A comparison of energy forms on the unit sphere. -/
structure FormControl (H K : Op N) (a C p : ℝ) : Prop where
  invariant : Rotational K
  positive : 0 < a
  factor : 1 ≤ C
  lower : ∀ v, ‖v‖ = 1 →
    expval K v + a*‖jz N v‖^2 - C*a*(N*p) ≤ expval H v
  upper : ∀ v, ‖v‖ = 1 →
    expval H v ≤ expval K v + C*a*‖jz N v‖^2 + C*a*(N*p)

/-- A charge penalty with operator-valued coefficients and arbitrary
additional terms of bounded norm is an example of the comparison. -/
theorem operator_control (hk : Rotational K) (ha : 0 < a) (hC : 1 ≤ C)
    {T V : Op N} (ht : ∀ v, a*‖v‖^2 ≤ expval T v)
    (hT : ‖T‖ ≤ C*a) (hV : ‖V‖ ≤ C*a*(N*p)) :
    FormControl (K + jz N*T*jz N + V) K a C p := by
  have he (v : Space N) :
      expval (K+jz N*T*jz N+V) v = expval K v + expval T (jz N v) + expval V v := by
    have hz : inner ℂ v (jz N (T (jz N v))) = inner ℂ (jz N v) (T (jz N v)) :=
      (z_symmetric N _ _).symm
    change (inner ℂ v (K v + jz N (T (jz N v)) + V v)).re = _
    rw [inner_add_right, inner_add_right, hz, Complex.add_re, Complex.add_re]
    rfl
  refine ⟨hk,ha,hC,?_,?_⟩
  · intro v hv
    rw [he]
    have h := abs_form_bound V v
    rw [hv,one_pow,mul_one] at h
    linarith only [ht (jz N v),(abs_le.mp (h.trans hV)).1]
  · intro v hv
    rw [he]
    have h := form_bound V v
    rw [hv,one_pow,mul_one] at h
    have hq := (form_bound T (jz N v)).trans
      (mul_le_mul_of_nonneg_right hT (sq_nonneg _))
    linarith only [hq,h,hV]

variable (hc : FormControl H K a C p)
include hc

theorem FormControl.energy (hp : 1 ≤ N*p) (hh : 0 < h)
    (g₀ : Ground (field K (jx N) h) E v) (g : Ground (field H (jx N) h) e ψ) :
    expval (field K (jx N) h) ψ - E + a*‖jz N ψ‖^2 ≤
      3*C*(Real.sqrt (a*h*N) + a*(N*p)) := by
  have ha := hc.positive
  have hC := hc.factor
  have hC' : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨f,w,gw⟩ := quadratic_ground hc.invariant (C*a) h
  have hu := penalty_cost hc.invariant (mul_pos hC' ha).le hh g₀ gw
  have hr : Real.sqrt (C*a*h*N) ≤ C*Real.sqrt (a*h*N) := by
    rw [show C*a*h*N = C*(a*h*N) by ring, Real.sqrt_mul hC'.le]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hC'.le
    rw [Real.sq_sqrt hC'.le]
    nlinarith
  have h₀ := g.minimum w
  have h₁ := g.mean
  have h₂ := gw.mean
  rw [gw.unit, one_pow, mul_one, field_form] at h₀
  rw [field_form] at h₁
  rw [field_form, system_energy] at h₂
  rw [field_form]
  linarith only [hc.lower ψ g.unit,hc.upper w gw.unit,hu,hr,h₀,h₁,h₂,(mul_pos hC' ha).le,
    mul_le_mul_of_nonneg_left hp (mul_pos hC' ha).le,
    mul_nonneg hC'.le (Real.sqrt_nonneg (a*h*N))]

theorem FormControl.moments (hp : 1 ≤ N*p) (hh : 0 < h)
    (g : Ground (field H (jx N) h) e ψ) :
    let b := 3*C*(Real.sqrt (a*h*N) + a*(N*p))
    a*‖jz N ψ‖^2 ≤ b ∧
      h*(‖jy N ψ‖^2+‖jz N ψ‖^2) ≤ h*(N/2) + N*b := by
  obtain ⟨E,w,g₀⟩ := base_ground hc.invariant h
  have he := hc.energy hp hh g₀ g
  have hl := g₀.minimum ψ
  rw [g.unit,one_pow,mul_one] at hl
  have ht := transverse_energy hc.invariant hh g₀.minimum ψ
  rw [g.unit,one_pow,mul_one] at ht
  constructor
  · linarith only [he,hl]
  · have hu := mul_le_mul_of_nonneg_left
      (show expval (field K (jx N) h) ψ - E ≤ 3*C*(Real.sqrt (a*h*N) + a*(N*p)) by
        linarith only [he,mul_nonneg hc.positive.le (sq_nonneg ‖jz N ψ‖)])
      (Nat.cast_nonneg N)
    linarith only [ht,hu,mul_le_mul_of_nonneg_left
      (abs_le.mp (mean_magnitude ψ g.unit)).2 hh.le]

/-- The field needed for the target automatically gives an axial
second moment of the corresponding order. -/
theorem FormControl.axial {A : ℝ} (hn : 0 < (N:ℝ)) (hp : 1 ≤ N*p)
    (hA : 0 < A) (g : Ground (field H (jx N) (targetField N a A p)) e ψ) :
    ‖jz N ψ‖^2 ≤ 3*C*(Real.sqrt A+1)*(N*p) := by
  have ha := hc.positive
  have hh := target_positive hn ha hA hp
  have h := (hc.moments hp hh g).1
  have hr : Real.sqrt (a*targetField N a A p*N) = Real.sqrt A * (a*(N*p)) := by
    have hs : 0 < N*p := zero_lt_one.trans_le hp
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hA.le]
    unfold targetField
    field_simp
  rw [hr] at h
  apply (mul_le_mul_iff_of_pos_left ha).mp
  linarith only [h]

end Squeezing.FieldGround

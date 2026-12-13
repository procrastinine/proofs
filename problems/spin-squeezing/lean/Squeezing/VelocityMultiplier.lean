module

public import Squeezing.VelocityClipping

@[expose] public section

/-!
# A class of operators stable under products and integration

A thermal estimate for ZU that allows a tradeoff between the thermal norm
of U and its energy change extends to arbitrary sums and Bochner integrals.
The left factors require only bounded operator norm. The right factors
also need a bound on the operator norm of the commutator with H.
-/

noncomputable section
namespace Squeezing.Velocity
open GuardHilbert TowerIdentity ChainOperators Ward HybridGibbs Conjecture
  MeasureTheory

variable {N : ℕ} {H D Z U V : Op N} {β L K C : ℝ}

def regular (H V : Op N) := ‖V‖ + ‖comm H V‖

theorem regular_nonneg : 0 ≤ regular H V := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem work_product (h : H.toLinearMap.IsSymmetric) :
    work H (V*U) β ≤ regular H V * work H U β := by
  have he : comm H (V*U) = comm H V * U + V * comm H U := by
    change H*(V*U)-(V*U)*H = (H*V-V*H)*U + V*(H*U-U*H)
    rw [sub_mul,mul_sub,mul_assoc,mul_assoc,mul_assoc]
    abel
  have hm : thermal H (comm H V * U) β ≤ ‖comm H V‖ * ‖U‖ :=
    (thermal_mul h).trans (mul_le_mul_of_nonneg_left (thermal_le_norm h) (norm_nonneg _))
  rw [work,he,regular,work]
  have hh := (thermal_add h).trans (add_le_add hm (thermal_mul (A:=V) (B:=comm H U) h))
  linarith only [hh,norm_mul_le V U,mul_nonneg (norm_nonneg (comm H V))
    (thermal_nonneg (A:=comm H U) (H:=H) (β:=β))]

structure Multiplier (H Z : Op N) (β C : ℝ) : Prop where
  positive : 0 ≤ C
  bound : ∀ (U : Op N) {K : ℝ}, 0 < K →
    thermal H (Z*U) β ≤ C * (K * thermal H U β + work H U β / K)

namespace Multiplier

theorem of_gaussian (h : H.toLinearMap.IsSymmetric) (s : D.toLinearMap.IsSymmetric)
    (hg : ∀ x, mgf H D β x ≤ Real.exp (L*x^2)) (hβ : 0 < β) (hl : 0 < L) :
    Multiplier H D β (1+4*projectionCost β L) := by
  have hc := projectionCost_nonneg hβ hl
  refine ⟨by positivity,fun U K hk => ?_⟩
  have hu := work_nonneg (H:=H) (U:=U) (β:=β)
  have ht := thermal_nonneg (H:=H) (A:=U) (β:=β)
  refine (left_product h s hg hβ hl hk).trans ?_
  rw [mul_div_assoc]
  linarith only [mul_nonneg hc (mul_nonneg hk.le ht),div_nonneg hu hk.le]

theorem grow (m : Multiplier H Z β C) (hl : C ≤ L) : Multiplier H Z β L := by
  refine ⟨m.positive.trans hl,fun U K hk => (m.bound U hk).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hl (add_nonneg (mul_nonneg hk.le thermal_nonneg)
    (div_nonneg work_nonneg hk.le))

theorem sandwich (m : Multiplier H Z β C) (h : H.toLinearMap.IsSymmetric) (P V : Op N) :
    Multiplier H (P*Z*V) β (‖P‖*C*regular H V) := by
  have hr := regular_nonneg (H:=H) (V:=V)
  refine ⟨mul_nonneg (mul_nonneg (norm_nonneg _) m.positive) hr,fun U K hk => ?_⟩
  have hv : thermal H (V*U) β ≤ regular H V * thermal H U β :=
    (thermal_mul h).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (norm_nonneg _)) thermal_nonneg)
  rw [mul_assoc,mul_assoc,mul_assoc,mul_assoc ‖P‖]
  refine (thermal_mul h).trans (mul_le_mul_of_nonneg_left ((m.bound _ hk).trans ?_)
    (norm_nonneg _))
  refine mul_le_mul_of_nonneg_left ?_ m.positive
  exact (add_le_add (mul_le_mul_of_nonneg_left hv hk.le)
    (div_le_div_of_nonneg_right (work_product h) hk.le)).trans_eq (by ring)

theorem smul (m : Multiplier H Z β C) (h : H.toLinearMap.IsSymmetric) (z : ℂ) :
    Multiplier H (z • Z) β (‖z‖*C) := by
  refine ⟨mul_nonneg (norm_nonneg _) m.positive,fun U K hk => ?_⟩
  change thermal H (z • (Z*U)) β ≤ _
  rw [thermal_smul h,mul_assoc]
  exact mul_le_mul_of_nonneg_left (m.bound U hk) (norm_nonneg _)

theorem sum (h : H.toLinearMap.IsSymmetric) {ι : Type*} {s : Finset ι}
    {T : ι → Op N} {c : ι → ℝ} (m : ∀ i ∈ s, Multiplier H (T i) β (c i)) :
    Multiplier H (∑ i ∈ s, T i) β (∑ i ∈ s, c i) := by
  refine ⟨Finset.sum_nonneg (fun i hi => (m i hi).positive),fun U K hk => ?_⟩
  rw [Finset.sum_mul,Finset.sum_mul]
  exact (thermal_sum h).trans (Finset.sum_le_sum fun i hi => (m i hi).bound U hk)

theorem integral (h : H.toLinearMap.IsSymmetric) {ι : Type*} [MeasurableSpace ι]
    {μ : Measure ι} {T : ι → Op N} {c : ι → ℝ} (hi : Integrable T μ) (hc : Integrable c μ)
    (m : ∀ᵐ i ∂μ, Multiplier H (T i) β (c i)) :
    Multiplier H (∫ i, T i ∂μ) β (∫ i, c i ∂μ) := by
  refine ⟨integral_nonneg_of_ae (m.mono fun _ hm => hm.positive),fun U K hk => ?_⟩
  let B := right U
  have he : (∫ i, T i * U ∂μ) = (∫ i, T i ∂μ)*U := B.integral_comp_comm hi
  have hi' : Integrable (fun i => T i * U) μ := hi.mul_const U
  have hf : Integrable (fun i => thermal H (T i * U) β) μ := by
    obtain ⟨b,E,he⟩ := eigenbasis _ h
    simp only [thermal_eq_norm he]
    exact ((thermalColumns b E β).integrable_comp hi').norm
  rw [←he,←integral_mul_const]
  exact (thermal_integral h hi').trans (integral_mono_ae hf (hc.mul_const _)
    (m.mono fun _ hm => hm.bound U hk))

end Multiplier

end Squeezing.Velocity

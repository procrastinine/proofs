module

public import Quench.Protocol.Heat

/-!
# Allocating time next to a mark

Take twice the ceiling of the reciprocal gap for the moment
order. A quarter of the gap suffices on each side. This leaves
room to vary all complex coordinates while retaining the same
power of the gap.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem trace_pow_swap (A B : H →ₗ[ℂ] H) (n : ℕ) :
    LinearMap.trace ℂ H ((A*B)^n) = LinearMap.trace ℂ H ((B*A)^n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [pow_succ,pow_succ' (B*A),← mul_assoc,mul_pow_mul,
      LinearMap.trace_mul_comm ℂ _ B,← mul_assoc]

theorem halfHeat_add (p : ℕ) : halfHeat p + halfHeat p = (p:ℝ)⁻¹ := by
  rw [halfHeat,mul_inv]
  ring

theorem evenly_spaced (ρ : Density H) (X : H →ₗ[ℂ] H) (p : ℕ) :
    LinearMap.trace ℂ H (heated ρ X p ^ p) =
      LinearMap.trace ℂ H ((ρ.heat ((p:ℝ)⁻¹ : ℝ) * X)^p) := by
  rw [heated,trace_pow_swap,← mul_assoc,← ρ.heat_add,← ofReal_add,halfHeat_add]

theorem even_order {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ p : ℕ, 0 < p ∧ Even p ∧ halfHeat p ≤ a/4 ∧ (p:ℝ) ≤ 4/a := by
  have h := Nat.ceil_pos.mpr (by positivity : 0 < 1/a)
  refine ⟨2*⌈1/a⌉₊,by positivity,Nat.even_mul.mpr (.inl even_two),?_,?_⟩
  · rw [halfHeat,inv_le_iff_one_le_mul₀ (by positivity)]
    push_cast
    linarith [(div_le_iff₀ ha).mp (Nat.le_ceil (1/a))]
  push_cast
  have hi := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/a)
  have hh := (le_div_iff₀ ha).mpr (show 1*a ≤ 1 by simpa)
  rw [show 4/a=4*(1/a) by ring]
  linarith

variable {ρ : Density H} {X : H →ₗ[ℂ] H} {C b a : ℝ} {s t : ℂ}

def heatBlock (ρ : Density H) (X : H →ₗ[ℂ] H) (s t : ℂ) := ρ.heat s * X * ρ.heat t

theorem heatBlock_factor (ρ : Density H) (X : H →ₗ[ℂ] H) (s t : ℂ) (p : ℕ) :
    heatBlock ρ X s t =
      ρ.heat (s-halfHeat p) * heated ρ X p * ρ.heat (t-halfHeat p) := by
  rw [heated,← mul_assoc,← mul_assoc,← ρ.heat_add,sub_add_cancel,mul_assoc,
    ← ρ.heat_add,add_sub_cancel,heatBlock]

theorem ThermalCap.block [FiniteDimensional ℂ H] (h : ThermalCap ρ X C b)
    (ha : 0 < a) (ha' : a ≤ 1) (hs : a/4 ≤ s.re) (ht : a/4 ≤ t.re) :
    TraceBound (heatBlock ρ X s t) (s.re+t.re) (C * 4^b * a^(-b)) := by
  obtain ⟨p,hp,he,hu,hv⟩ := even_order ha ha'
  have hs' : 0 ≤ (s - halfHeat p).re := by rw [sub_re,ofReal_re]; linarith
  have ht' : 0 ≤ (t - halfHeat p).re := by rw [sub_re,ofReal_re]; linarith
  have hh := ((h.faithful.heat_bound hs').mul (h.factor hp he)).mul (h.faithful.heat_bound ht')
  rw [sub_re,sub_re,ofReal_re,one_mul,mul_one,
    show s.re-halfHeat p+(p:ℝ)⁻¹+(t.re-halfHeat p) = s.re+t.re by linarith [halfHeat_add p]] at hh
  rw [heatBlock_factor ρ X s t p]
  apply hh.mono
  have hi := Real.rpow_le_rpow (Nat.cast_nonneg p) hv h.exponent
  rw [Real.div_rpow (by norm_num) ha.le,div_eq_mul_inv,← Real.rpow_neg ha.le] at hi
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left hi h.constant.le

end Quench.Protocol
end

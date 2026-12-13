module

public import Quench.Protocol.Schatten

/-!
# Thermal powers and equally spaced measurements

For a faithful state the finite spectral sum with exponent z is
its complex power. The thermal cap is expressed directly by even
trace moments of each symmetrically heated mark. This avoids any
reference to a separate matrix norm in the hypotheses.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace State

variable (ρ : Density H)

def heat (z : ℂ) := spectralMap ρ.basis (fun j => exp ((Real.log (ρ.weight j):ℂ)*z))

theorem heat_apply (z : ℂ) (j : EigenIndex H) :
    ρ.heat z (ρ.basis j) = exp ((Real.log (ρ.weight j):ℂ)*z) • ρ.basis j :=
  spectralMap_basis _ _ _

theorem heat_zero : ρ.heat 0 = 1 := by
  ext x
  simp [heat,spectralMap_one]

theorem heat_add (s t : ℂ) : ρ.heat (s+t) = ρ.heat s * ρ.heat t := by
  ext x
  simp only [heat,mul_apply_eq_comp,spectralMap_mul,mul_add,exp_add]

theorem heat_symmetric (s : ℝ) : (ρ.heat s).IsSymmetric := by
  have he := spectralMap_symmetric ρ.basis (fun j => Real.exp (Real.log (ρ.weight j)*s))
  simp only [ofReal_exp,ofReal_mul] at he
  exact he

theorem heat_differentiable {t : ℂ → ℂ} {v : ℂ → H} (ht : Differentiable ℂ t)
    (hv : Differentiable ℂ v) : Differentiable ℂ (fun s => ρ.heat (t s) (v s)) := by
  simp only [heat,spectralMap_apply]
  apply Differentiable.fun_sum
  intro j _
  have hi : Differentiable ℂ (fun s => ⟪ρ.basis j,v s⟫_ℂ) :=
    (innerSL ℂ (ρ.basis j)).differentiable.comp hv
  exact ((show Differentiable ℂ (fun s => exp ((Real.log (ρ.weight j):ℂ)*t s)) by
    fun_prop).mul hi).smul (differentiable_const _)

def heatFactor (ρ : Density H) : PowerFactor H where
  basis := ρ.basis
  weight := ρ.weight
  unit := fun _ => 1
  nonnegative := ρ.nonnegative
  mass := ρ.mass.le
  bound _ := by simp

variable {ρ}

theorem Faithful.heat_bound (h : ρ.Faithful) {z : ℂ} (hz : 0 ≤ z.re) :
    TraceBound (ρ.heat z) z.re 1 := by
  have he : ρ.heat z = ρ.heatFactor.op z := by
    unfold heat PowerFactor.op
    refine congrArg (spectralMap ρ.basis) ?_
    funext i
    simp [PowerFactor.coeff,heatFactor,(h i).ne']
  rw [he]
  exact TraceBound.factor _ hz

theorem Faithful.heat_one (h : ρ.Faithful) :
    ρ.heat 1 = spectralMap ρ.basis (fun j => ρ.weight j) := by
  refine congrArg (spectralMap ρ.basis) ?_
  funext i
  rw [mul_one,← ofReal_exp,Real.exp_log (h i)]

theorem Faithful.trace_one (h : ρ.Faithful) : LinearMap.trace ℂ H (ρ.heat 1) = 1 := by
  rw [h.heat_one,LinearMap.trace_eq_sum_inner _ ρ.basis]
  simp only [spectralMap_basis,inner_smul_right]
  simp [← ofReal_sum,ρ.mass]

end State

def halfHeat (p : ℕ) := (2 * (p:ℝ))⁻¹

def heated (ρ : Density H) (X : H →ₗ[ℂ] H) (p : ℕ) :=
  ρ.heat (halfHeat p) * X * ρ.heat (halfHeat p)

structure ThermalCap (ρ : Density H) (X : H →ₗ[ℂ] H) (C b : ℝ) : Prop where
  faithful : ρ.Faithful
  symmetry : X.IsSymmetric
  constant : 0 < C
  exponent : 0 ≤ b
  moment : ∀ p : ℕ, 0 < p → Even p →
    ‖LinearMap.trace ℂ H (heated ρ X p ^ p)‖ ≤ (C * (p:ℝ)^b)^p

variable {ρ : Density H} {X : H →ₗ[ℂ] H} {C b : ℝ}

theorem heated_symmetric (ρ : Density H) (h : X.IsSymmetric) (p : ℕ) :
    (heated ρ X p).IsSymmetric := by
  intro x y
  simp only [heated,mul_apply_eq_comp,ρ.heat_symmetric _ _ _,h _ _]

theorem ThermalCap.factor [FiniteDimensional ℂ H] (h : ThermalCap ρ X C b)
    {p : ℕ} (hp : 0 < p) (he : Even p) :
    TraceBound (heated ρ X p) ((p:ℝ)⁻¹) (C * (p:ℝ)^b) :=
  symmetric_power_bound (heated_symmetric ρ h.symmetry p) he hp
    (mul_pos h.constant (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp) _)) (h.moment p hp he)

end Quench.Protocol
end

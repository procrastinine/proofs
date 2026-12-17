import Kpz.ThermalCurrent.VertexQuadraticSingleton
import Kpz.ThermalCurrent.ScalarBlock

/-!
# The weighted trace space of an incoming register

Right multiplication by the positive square root realizes the weighted
trace norm in an ordinary Euclidean space. Working with its image
avoids choosing a basis in any multiplicity space.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

def mean (ρ X : Mat α) := (trace (ρ*X)).re

lemma mean_mono (hρ : 0 ≤ ρ) (he : X ≤ Y) : mean ρ X ≤ mean ρ Y := by
  have hh : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have hm := ThermalState.trace_mono (sandwich_mono he (CFC.sqrt ρ))
  rw [hh,trace_mul_comm _ (CFC.sqrt ρ),← Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self ρ hρ,
    trace_mul_comm _ (CFC.sqrt ρ),← Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self ρ hρ] at hm
  exact (Complex.le_def.mp hm).1

lemma mean_mono_left (hY : 0 ≤ Y) (he : ρ ≤ X) : mean ρ Y ≤ mean X Y := by
  unfold mean
  rw [trace_mul_comm,trace_mul_comm X]
  exact mean_mono hY he

def weighted (ρ : Mat α) : Mat α →ₗ[ℂ] EuclideanSpace ℂ (α × α) :=
  hsEquiv.toLinearMap ∘ₗ LinearMap.mulRight ℂ (CFC.sqrt ρ)

theorem weighted_sq (hρ : 0 ≤ ρ) (X : Mat α) :
    ‖weighted ρ X‖^2 = mean ρ (Xᴴ * X) := by
  change hn (X * CFC.sqrt ρ)^2 = _
  have hh : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  rw [hn_sq,conjTranspose_mul,hh,← Matrix.mul_assoc,trace_mul_comm _ (CFC.sqrt ρ),
    ← Matrix.mul_assoc,← Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self ρ hρ,Matrix.mul_assoc,mean]

structure Faithful (ρ : Mat α) : Prop where
  lower : (1/2:ℝ) • (1:Mat α) ≤ ρ
  upper : ρ ≤ (2:ℝ) • (1:Mat α)

lemma Faithful.nonnegative (h : Faithful ρ) : 0 ≤ ρ :=
  (smul_nonneg (by norm_num) zero_le_one).trans h.lower

lemma mean_bound (hp : Faithful ρ) (hX : 0 ≤ X) :
    (trace X).re / 2 ≤ mean ρ X ∧ mean ρ X ≤ 2*(trace X).re := by
  have hl := mean_mono_left hX hp.lower
  have hu := mean_mono_left hX hp.upper
  rw [mean,Matrix.smul_mul,one_mul,trace_smul,← Complex.coe_smul,
    smul_eq_mul,Complex.re_ofReal_mul] at hl
  conv_rhs at hu =>
    rw [mean,Matrix.smul_mul,one_mul,trace_smul,← Complex.coe_smul,
      smul_eq_mul,Complex.re_ofReal_mul]
  exact ⟨by linarith,hu⟩

lemma Faithful.weighted_bound (hp : Faithful ρ) (X : Mat α) :
    hn X^2 / 2 ≤ ‖weighted ρ X‖^2 ∧ ‖weighted ρ X‖^2 ≤ 2 * hn X^2 := by
  rw [weighted_sq hp.nonnegative,hn_sq]
  exact mean_bound hp (star_mul_self_nonneg X)

lemma Faithful.injective (hp : Faithful ρ) : Function.Injective (weighted ρ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro Z hz
  have hh := (hp.weighted_bound Z).1
  rw [hz,norm_zero] at hh
  exact hn_eq_zero (by nlinarith [hn_nonneg Z])

abbrev Space (P : Quadratic V α s h) (ρ : Mat α) :=
  LinearMap.range ((weighted ρ).comp P.isotype.subtype)

def realize (P : Quadratic V α s h) (hp : Faithful ρ) : P.isotype ≃ₗ[ℂ] P.Space ρ :=
  LinearEquiv.ofInjective _ (hp.injective.comp P.isotype.subtype_injective)

lemma realize_apply (hp : Faithful ρ) (x : P.isotype) :
    (P.realize hp x).val = weighted ρ x.val := rfl

lemma realize_norm (hp : Faithful ρ) (x : P.isotype) :
    ‖P.realize hp x‖^2 = mean ρ (x.valᴴ * x.val) := weighted_sq hp.nonnegative x.val

end Quadratic
end Kpz.ThermalCurrent

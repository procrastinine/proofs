import Kpz.ThermalCurrent.VertexLaurentInterval
import Kpz.ThermalCurrent.VertexLaurentMass
import Kpz.ThermalCurrent.VertexQuadraticRapid

/-!
# Uniform bounds on the fresh polynomial and its inverse

At a positive shift the constant coefficient is a positive scalar
times a unitary gate. The scalar lies between one and a fixed
constant, so inverting the coefficient introduces no power of the
register size.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

open Kpz.ThermalRegister
open Quadratic

variable {τ ε : Scale I} {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {t : I} {ι : Type} [Fintype ι] [DecidableEq ι]


open Kpz.ThermalRegister.Casimir

lemma fresh_level {R : Table β (Fin d)} (hr : TableBound τ 0 R) :
    Level B M False 0 (freshTable α R) :=
  fun i j => ((hr.fresh (B:=B)) i j).clean M

lemma Blended.scaled {U : Table (Pair α β) ι} {z : I → ℂ}
    (hz : Bound τ 0 z) (hu : Blended B M k U) : Blended B M k (z • U) := by
  obtain ⟨C,hC,hh⟩ := hz
  have hc : Uniform (z • (1:Family β)) := by
    refine ⟨C,hC,fun t => ?_⟩
    change ‖z t • (1:Mat (β t))‖ ≤ C
    simpa only [norm_smul,norm_one,mul_one,pow_zero] using hh t
  intro i j
  have he := (Span.free (B:=B) (M:=M) (allow:=True) hc).mul (hu i j)
  rw [zero_add] at he
  have hr : right α (z • (1:Family β)) = z • (1:Family (Pair α β)) := by
    ext1 t
    change siteHom _ _ (z t • 1) = z t • (1:Mat (α t × β t))
    rw [map_smul,map_one]
  rw [hr,smul_mul_assoc,one_mul] at he
  exact he

namespace Source

variable (P : Source V β h) (τ : Scale I)

def normalizer (t : I) : ℝ :=
  r (P.s t) h (P.speed τ t) / P.speed τ t ^ 2

def scalar (t : I) : ℂ := P.normalizer τ t

def slopeTable := table fun t => τ.z t • slope (P.gate t) (τ.value t)⁻¹

def baseTable := P.scalar τ • P.gateTable τ

def inverseTable := (P.scalar τ)⁻¹ • star (P.gateTable τ)

lemma normalizer_bounds (t : I) : 1 ≤ P.normalizer τ t ∧
    P.normalizer τ t ≤ 1 + size h := by
  have hh := (P.gate t).pos
  have hu := P.speed_pos τ t
  have hz := (width_sub_pos (P.s t) hh).le
  unfold normalizer
  rw [one_le_div (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · linarith [r_lower (P.s t) h (P.speed τ t)]
  refine (r_upper _ hh _).trans ?_
  have hw := (width_le hh (P.pos t)).trans
    (mul_le_mul_of_nonneg_left (P.speed_ge τ t) (by positivity))
  have he := pow_le_pow_left₀ (width_pos (P.s t) hh).le hw 2
  rw [mul_pow] at he
  unfold Quadratic.size
  linarith

lemma scalar_nonzero (t : I) : P.scalar τ t ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (P.normalizer_bounds τ t).1).ne'

lemma scalar_bounded : Bound τ 0 (P.scalar τ) := by
  refine ⟨1+size h,by unfold Quadratic.size; positivity,fun t => ?_⟩
  obtain ⟨h₁,h₂⟩ := P.normalizer_bounds τ t
  rw [scalar,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith),pow_zero,mul_one]
  exact h₂

lemma inverse_bounded : Bound τ 0 (P.scalar τ)⁻¹ := by
  refine ⟨1,zero_le_one,fun t => ?_⟩
  have h₁ := (P.normalizer_bounds τ t).1
  rw [Pi.inv_apply,norm_inv,scalar,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith),pow_zero,mul_one]
  exact inv_le_one_of_one_le₀ h₁

lemma pack_base (t : I) : pack t (P.baseTable τ) =
    (τ.z t)^2 • base (P.gate t) (τ.value t)⁻¹ := by
  rw [baseTable,pack_scale,gateTable,pack_table,actual,base,
    (P.gate t).normalized_L,smul_smul,smul_smul]
  congr 1
  unfold scalar normalizer speed Scale.z
  push_cast
  rw [mul_pow,inv_pow,div_eq_mul_inv,mul_inv,inv_inv]
  ring

variable [NeZero d]

lemma slope_bounded : TableBound τ 0 (P.slopeTable τ) := by
  intro i j
  refine ⟨2+size h,by unfold Quadratic.size; positivity,fun t => ?_⟩
  have hx := τ.pos t
  have hh := size_pos (P.gate t).pos
  rw [← pack_block (P.slopeTable τ),slopeTable,pack_table,pow_zero,mul_one]
  refine (Kpz.ThermalVertex.norm_entry i j _).trans ?_
  rw [slope,norm_smul,Scale.z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hx.le).trans ?_
  rw [norm_smul,norm_smul,norm_one,mul_one,norm_mul,Complex.norm_ofNat,
      Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),
      mul_add,← mul_assoc,mul_comm _ 2,mul_assoc, mul_inv_cancel₀ hx.ne',mul_one]
  exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) (τ.small t)).trans
    ((P.gate t).norm_scaled (P.pos t) _))

end Source
end Kpz.ThermalCurrent.Laurent

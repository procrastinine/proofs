import Kpz.Ballistic.Large

/-!
# The first coefficient at infinity

Write the normalized gate as a smooth function of the reciprocal
parameter. Its value at zero may include a fixed sign matrix. The
first derivative in that coordinate determines the limit of the
incoming coupling after differentiation and rescaling.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
variable {F : ℝ → Gate α d} {u : ℝ}
variable {S : Term α d}

/-- In the reciprocal parameter the gate starts at a fixed unitary
and has first coefficient `S * (i X)`. Two derivatives suffice. -/
structure Expansion (F : ℝ → Gate α d) (S X : Term α d) where
  f : ℝ → Term α d
  smooth : ContDiffAt ℝ 2 f 0
  base : f 0 = S
  unit : Sᴴ * S = 1
  first : HasDerivAt f (Complex.I • (S * X)) 0
  same : gateFn F =ᶠ[atTop] fun u => f u⁻¹

def rescale (u : ℝ) : ℂ := ((-(u^3)/2 : ℝ) : ℂ)

namespace Expansion

variable (a : Expansion F S X)

def incoming (t : ℝ) := (-Complex.I) • ((a.f t)ᴴ * deriv a.f t)

omit [Nonempty α] [NeZero d] in
lemma at_zero : a.incoming 0 = X := by
  rw [incoming,a.first.deriv,a.base,Matrix.mul_smul,← Matrix.mul_assoc,a.unit,
    Matrix.one_mul,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

omit [Nonempty α] [NeZero d] in
lemma smooth_incoming : ContDiffAt ℝ 1 a.incoming 0 := by
  have hd : ContDiffAt ℝ 1 (deriv a.f) 0 := a.smooth.derivWithin le_rfl
  have hs : ContDiffAt ℝ 1 a.f 0 := a.smooth.of_le (by decide)
  let L := (starL ℝ : Term α d ≃L[ℝ] Term α d).toContinuousLinearMap
  have hh : ContDiffAt ℝ 1 (fun t => (a.f t)ᴴ) 0 := L.contDiff.contDiffAt.comp 0 hs
  exact (contDiffAt_const (c:=-Complex.I)).smul (hh.mul hd)

omit [Nonempty α] [NeZero d] in
lemma coupling_eq :
    coupling F false =ᶠ[atTop] fun u => (u⁻¹ ^ 2 : ℝ) • a.incoming u⁻¹ := by
  have hx := tendsto_inv_atTop_zero (𝕜:=ℝ)
  filter_upwards [nearby a.same,hx.eventually (a.smooth.eventually (by decide)),
    eventually_gt_atTop (0:ℝ)] with u he hu hp
  have hm := (hu.differentiableAt (by decide)).hasDerivAt.scomp u (hasDerivAt_inv hp.ne')
  have hr : gateFn F =ᶠ[𝓝 u] fun x => a.f x⁻¹ := he
  change coupling F false u = _
  simp only [coupling,Bool.false_eq_true,ite_false]
  change Complex.I • ((gateFn F u)ᴴ * deriv (gateFn F) u) = _
  rw [hr.eq_of_nhds,hr.deriv_eq,show (fun x => a.f x⁻¹) = a.f ∘ (fun x : ℝ => x⁻¹) from rfl,
    hm.deriv,Matrix.mul_smul,inv_pow,neg_smul,smul_neg,smul_comm Complex.I,incoming,neg_smul,
    smul_neg]

include a in
omit [Nonempty α] [NeZero d] in
lemma vanishes : Tendsto (coupling F false) atTop (𝓝 0) := by
  have hx := tendsto_inv_atTop_zero (𝕜:=ℝ)
  have hh := (hx.pow 2).smul (a.smooth_incoming.continuousAt.tendsto.comp hx)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_smul] at hh
  exact hh.congr' a.coupling_eq.symm

omit [Nonempty α] [NeZero d] in
lemma scaled_formula :
    (fun u => rescale u • deriv (coupling F false) u) =ᶠ[atTop]
      fun u => (u⁻¹/2 : ℝ) • deriv a.incoming u⁻¹ + a.incoming u⁻¹ := by
  have hx := tendsto_inv_atTop_zero (𝕜:=ℝ)
  filter_upwards [nearby a.coupling_eq,hx.eventually (a.smooth_incoming.eventually (by decide)),
    eventually_gt_atTop (0:ℝ)] with u he hu hp
  have hm := (hu.differentiableAt (by decide)).hasDerivAt.scomp u (hasDerivAt_inv hp.ne')
  have hd := ((hasDerivAt_inv hp.ne').pow 2).smul hm
  have hh : coupling F false =ᶠ[𝓝 u] fun t => (t⁻¹ ^ 2 : ℝ) • a.incoming t⁻¹ := he
  have eq := hh.deriv_eq.trans hd.deriv
  change rescale u • deriv (coupling F false) u = _
  rw [eq,Pi.pow_apply,rescale,Complex.coe_smul,smul_add,smul_smul,smul_smul,smul_smul]
  congr 1
  · congr 1
    field_simp
  · rw [show -(u ^ 3) / 2 * (↑(2:ℕ) * u⁻¹ ^ (2-1:ℕ) * -(u^2)⁻¹) = (1:ℝ) by
      norm_num; field_simp,one_smul]
    rfl

include a in
omit [Nonempty α] [NeZero d] in
lemma scaled : Tendsto (fun u => rescale u • deriv (coupling F false) u) atTop (𝓝 X) := by
  have hx := tendsto_inv_atTop_zero (𝕜:=ℝ)
  have hd : ContDiffAt ℝ 0 (deriv a.incoming) 0 := a.smooth_incoming.derivWithin le_rfl
  have ht := ((hx.div_const 2).smul (hd.continuousAt.tendsto.comp hx)).add
    (a.smooth_incoming.continuousAt.tendsto.comp hx)
  rw [zero_div,zero_smul,zero_add,a.at_zero] at ht
  exact ht.congr' a.scaled_formula.symm

end Expansion


end Kpz.Ballistic

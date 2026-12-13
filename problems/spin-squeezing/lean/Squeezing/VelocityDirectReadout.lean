module

public import Squeezing.VelocityDirectTransfer
public import Squeezing.VelocityMeanSpin

@[expose] public section

/-!
# The readout after a measurement on the magnet

A bounded change of energy and initial orientation accuracy suffice
to replace the observed spin by the same corrected increment. This
does not require the angular average of the output to equal the original
Gibbs density.
-/

noncomputable section
namespace Squeezing.Velocity
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum RotationSpectrum.Radius RotationSpectrum.Spin Filter
open scoped Topology

section Finite

variable {N k : ℕ} {H A B : Op N} {K C R : ℝ}

def pairCost (k : ℕ) (K C : ℝ) := 2*C*C + localRate (k+k) K (2*C*C)

theorem pair_regular (e : Expansion H k K (K*N))
    (a : Average A k C (R^2)) (b : Average B k C (R^2)) :
    regular H (A*B) ≤ pairCost k K C :=
  add_le_add (Expansion.norm (a.mul b))
    (Expansion.norm ((a.mul b).deriv (e.grow (by omega) le_rfl le_rfl)))

theorem one_sub_regular (H B : Op N) :
    regular H (1-B) ≤ 1 + regular H B := by
  have he : comm H (1-B) = -(comm H B) := by
    change H*(1-B)-(1-B)*H = -(H*B-B*H)
    rw [mul_sub,sub_mul,mul_one,one_mul]
    abel
  rw [regular,he,norm_neg,regular,←add_assoc]
  exact add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left norm_one.le _)) _

end Finite

variable {α : Type*} {l : Filter α} {N : α → ℕ}
  {H A Q σ : ∀ i, Op (N i)} {R t : α → ℝ} {k : ℕ} {β K C D M : ℝ}
  {ι : α → Type*} [∀ i, Fintype (ι i)] {T : ∀ i, ι i → Op (N i)}

namespace OrderedPath

variable (p : OrderedPath l H A R t k K C β)
include p

theorem radial_multiplier : ∀ᶠ i in l, Multiplier (H i)
    (jump (H i) (A i) (R i) (t i)*(1-star (A i)*A i)) β
    (speedCost k K (2*C) β * (1+pairCost k K C)) := by
  filter_upwards [p.energy,p.average,p.adjoint,p.speed] with i ei ai bi vi
  exact vi.left.times (p.hermitian i)
    ((one_sub_regular _ _).trans (add_le_add_right (pair_regular ei bi ai) _))

theorem tangent_multiplier : ∃ L, ∀ᶠ i in l, Multiplier (H i)
    (tangentError (H i) (A i) (R i) (t i)) β L := by
  let v := speedCost k K (2*C) β
  let w := speedCost (k+(k+k)) K (2*correctedBudget C) β
  refine ⟨w + ‖(2:ℂ)⁻¹‖ * (v + v*pairCost k K C),?_⟩
  filter_upwards [p.energy,p.average,p.speed,p.reversed.speed,p.corrected_speed]
    with i ei ai vi vi' wi
  have hs := vi'.left.smul (p.hermitian i) (-1)
  rw [Spin.scalar_neg,one_smul,norm_neg,norm_one,one_mul,←jump_star] at hs
  have hr : regular (H i) (A i ^ 2) ≤ pairCost k K C := by rw [sq]; exact pair_regular ei ai ai
  exact wi.left.sub
    ((vi.left.add (hs.times (p.hermitian i) hr) (p.hermitian i)).smul (p.hermitian i) _)
    (p.hermitian i)

theorem direct_readout
    (hq : ∀ i, (Q i).toLinearMap.IsSymmetric) (hc : ∀ i, Commute (H i) (Q i))
    (ha : ∀ i, Charged (Q i) (A i) 1)
    (c : ∀ᶠ i in l, Compatible (H i) (Q i) (σ i) (T i) β)
    (hw : ∀ᶠ i in l, workload (H i) (T i) β ≤ M)
    (hal : ∀ᶠ i in l, Ward.prepared (σ i) (A i-star (A i)) ≤ D/R i) :
    Tendsto (fun i => Ward.prepared (σ i)
      (jump (H i) (correct (A i)) (R i) (t i)-observed (H i) (A i) (R i) (t i)))
      l (𝓝 0) := by
  obtain ⟨L,hm⟩ := p.tangent_multiplier
  have hz := direct_limit p.hermitian hq p.temp.le c hw
    (fun i => tangent_charge (p.hermitian i) (hc i) (hq i) (ha i)) hm p.tangent
  have hr := direct_limit p.hermitian hq p.temp.le c hw
    (r:=(-1)+0) (fun i =>
      (jump_charge (p.hermitian i) (hc i) ((ha i).adjoint (hq i))).mul
        ((Charged.identity (Q i)).sub
          (Charged.zero.mpr (((ha i).adjoint (hq i)).invariant (hq i)))))
    p.reversed.radial_multiplier p.reversed.radial_left
  have ht := (tendsto_inv_atTop_zero.comp p.waiting).const_mul ((2*C*C+1)*D)
  have hb := hz.add ((hr.add ht).const_mul 2⁻¹)
  rw [mul_zero,add_zero,mul_zero,add_zero] at hb
  refine squeeze_zero' (Eventually.of_forall fun _ => Ward.prepared_nonneg) ?_ hb
  filter_upwards [p.average,p.time,c,hal] with i ai ti ci hi
  simpa only [Function.comp_apply,div_eq_mul_inv] using!
    observed_residual (p.hermitian i) ci.positive ai (p.scale i) ti hi

end OrderedPath
end Squeezing.Velocity

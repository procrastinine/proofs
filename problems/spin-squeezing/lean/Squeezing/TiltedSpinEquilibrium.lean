module

public import Squeezing.TiltedSpinBalance

@[expose] public section

/-!
# Rotational identities in the two transverse directions

We record the two trace identities in a form that does not require
the explicit Gibbs density. They give equal transverse variances,
zero real correlations of Y with every charge power, and a charge
moment recurrence.
-/

noncomputable section
namespace Squeezing.TiltedSpin

open ChainOperators Conjecture GuardHilbert HybridCasimir HybridGibbs
open Mixed MixedNoise GraphEnergy.Thermal ProductEnergy ProductEnergy.Collective
open GibbsSymmetry Velocity TowerIdentity
open GraphCost hiding initial
open Finset
open Complex (I)
open scoped InnerProductSpace

variable {N k l : ℕ} {K T U V σ : Op N} {β J m A a p : ℝ}

structure Equilibrium (σ : Op N) (p : ℝ) : Prop extends Density σ where
  parameter : 0 < p
  invariant : Commute σ (jx N)
  normal : ∀ ⦃T⦄, star T = T →
    mean σ (I • (jy N*T)) = -p*mean σ (jz N*T)
  tangent : ∀ ⦃T⦄, star T = T →
    mean σ (I • (jz N*T)) = p*mean σ (jy N*T)

theorem equilibrium (hk : Rotational K) (h : Peak K β J m A) :
    Equilibrium (initial K β J m) (Real.tanh (β*J/2*m)) := by
  have hxy : jx N * jy N - jy N * jx N = I • jz N := (spin_algebra N).1
  have hzx : jz N * jx N - jx N * jz N = I • jy N := (spin_algebra N).2.2
  refine ⟨initial_density hk _ _ _,?_,commute_initial hk _ _ _,fun T ht => ?_,fun T ht => ?_⟩
  · have hp : 0 < β*J/2*m := mul_pos h.scale h.radius
    rw [Real.tanh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by positivity)
  · refine balance hk (starZ N) (starY N)
      (hk.z.add_right (HybridQuench.commute_scalar hk.y.symm I).symm) ?_ β J m ht
    rw [add_mul,mul_add,scalar_mul,mul_scalar,sub_eq_iff_eq_add.mp hzx,
      sub_eq_iff_eq_add.mp hxy,smul_add,smul_smul,Complex.I_mul_I]
    module
  · have hm : star (-jz N) = -jz N := by rw [star_neg (jz N),starZ]
    have hc : Commute K (-jz N) := hk.z.neg_right
    have he : (jy N+I • (-jz N)) * jx N - jx N * (jy N+I • (-jz N)) =
        jy N+I • (-jz N) := by
      rw [smul_neg,add_mul,mul_add,neg_mul (I • jz N) (jx N),mul_neg (jx N) (I • jz N),
        scalar_mul,mul_scalar,sub_eq_iff_eq_add.mp hzx,sub_eq_iff_eq_add.mp hxy,
        smul_add,smul_smul,Complex.I_mul_I]
      module
    have hh := balance hk (starY N) hm
      (hk.y.add_right (HybridQuench.commute_scalar hc.symm I).symm) he β J m ht
    rw [neg_mul (jz N) T,smul_neg,negate] at hh
    linarith only [hh]

def slopeOp (N k : ℕ) := I • (jz N^k*jy N - jy N*jz N^k)

theorem slope_one (N : ℕ) : slopeOp N 1 = jx N := by
  have hyz : jy N*jz N - jz N*jy N = I • jx N := (spin_algebra N).2.1
  rw [slopeOp,pow_one,←neg_sub,hyz,smul_neg,smul_smul,Complex.I_mul_I]
  module

namespace Equilibrium

theorem isotropic (h : Equilibrium σ p) :
    mean σ (jy N^2) = mean σ (jz N^2) := by
  have he := skew h.toDensity (starY N) (starZ N)
  rw [h.normal (starZ N),h.tangent (starY N)] at he
  rw [sq,sq]
  exact mul_left_cancel₀ h.parameter.ne' (by linarith only [he])

theorem orthogonal (h : Equilibrium σ p) (k : ℕ) : mean σ (jy N * jz N^k) = 0 := by
  have hs : star (jz N^k) = jz N^k := by rw [star_pow,starZ]
  have he := skew h.toDensity (starZ N) hs
  rw [(Commute.refl (jz N)).pow_right k |>.eq] at he
  have hh := h.tangent hs
  rw [(Commute.refl (jz N)).pow_right k |>.eq] at hh
  exact (mul_eq_zero.mp (show p*mean σ (jy N*jz N^k) = 0 by linarith only [he,hh])).resolve_left
    h.parameter.ne'

theorem recurrence (h : Equilibrium σ p) (k : ℕ) :
    mean σ (slopeOp N k) = 2*p*mean σ (jz N^(k+1)) := by
  have hs : star (jz N^k) = jz N^k := by rw [star_pow,starZ]
  rw [slopeOp,scalar_sub,mean_sub,skew h.toDensity hs (starY N),h.normal hs,pow_succ']
  ring

theorem charge (h : Equilibrium σ p) : 2*p*mean σ (jz N^2) = mean σ (jx N) := by
  simpa only [slope_one] using (h.recurrence 1).symm

end Equilibrium

end Squeezing.TiltedSpin

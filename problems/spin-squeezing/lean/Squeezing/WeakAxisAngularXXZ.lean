module

public import Squeezing.WeakAxisAngularBonds
public import Squeezing.RadiusFinite

@[expose] public section

/-!
# Removing the scalar energy offset in a normalized XXZ Hamiltonian
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {g c h t a : ℝ} {v w : Space N}

namespace Angular
open Pairs GraphSpin GraphSpin.Angle GraphEnergy.Sharp
open GibbsSymmetry (mul_scalar scalar_mul)
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet
  (C C_commute C_star C_idem C_charge P_star P_C Ladders ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable {W : Mat N} {i j k l r : ℕ} {H T K : Op N} {q : ℝ}


open GraphDynamics (factor_action conjugate conjugate_cancel)
open Velocity (translate)
open Radius (H_charge H_reflection H_symm singletCost)
variable {d : ℝ}

theorem half_form (W : Mat N) (v : Space N) :
    expval (pairExchange ((1/2:ℝ) • W)) v = 1/2*singletCost W v := by
  rw [pair_form]
  simp only [singletCost,Matrix.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

theorem isotropic_shift (hh : ∀ i, W i i = 0) (hr : ∀ i, ∑ j, W i j = 1) :
    pairExchange ((1/2:ℝ) • W) = Radius.G W 1 0 := by
  rw [←sub_eq_zero,←norm_le_zero_iff]
  apply norm_of_form _ le_rfl
  · intro v
    have ht : W.trace = 0 := by simp [Matrix.trace,Matrix.diag_apply,hh]
    rw [eval_sub,half_form,Radius.cost_identity hr,ht,Radius.G,Radius.H,GraphDynamics.xxz,
      one_smul,zero_sub,form_add,eval_neg,expval_rsmul,expval_rsmul,eval_one]
    ring_nf
    simp
  rw [star_sub (pairExchange _) (Radius.G W 1 0),pair_symmetric,
    show star (Radius.G W 1 0) = _ from ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (Radius.G_symm W 1 0)]

theorem anisotropic_shift (hh : ∀ i, W i i = 0) (hr : ∀ i, ∑ j, W i j = 1) (g : ℝ) :
    Radius.G W (1-g) 0 = pairExchange ((1/2:ℝ) • W) +
      (g:ℂ) • component Z ((1/2:ℝ) • W) := by
  rw [isotropic_shift hh hr]
  simp only [Radius.G,Radius.H,GraphDynamics.xxz,V,one_smul,component_scale,
    Complex.ofReal_sub,Complex.ofReal_one]
  module

theorem scalar_invariance (hs : H.toLinearMap.IsSymmetric) (T : Op N) (c t : ℝ)
    (v : Space N) : translate (H + (c:ℂ) • (1:Op N)) T t v = translate H T t v := by
  let A := (c:ℂ) • (1:Op N)
  have ha : A.toLinearMap.IsSymmetric := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    change star A = A
    unfold A
    rw [star_smul _ (1:Op N),star_one,Complex.star_def,Complex.conj_ofReal]
  have hc (Z : Op N) : Commute A Z := HybridQuench.commute_scalar (Commute.one_left _) _
  have hx := (propagator_commutes (hc T) t).symm.eq
  apply sub_eq_zero.mp
  rw [←norm_eq_zero,←sub_apply,add_comm H,factor_action (hc H) hs,sub_apply,
    show translate A T t = conjugate A A T t from rfl,conjugate_cancel ha,
    ←mul_apply_eq_comp,hx,mul_apply_eq_comp,sub_self,norm_zero]

theorem normalized_action {n : ℕ} {W : Mat (n+2)} {T : Op (n+2)}
    (hh : ∀ i, W i i = 0) (hr : ∀ i, ∑ j, W i j = 1)
    (G : Graph (pairExchange ((1/2:ℝ) • W)) ((1/2:ℝ) • W) (1/2) d)
    (p : Scale (n+2) (lengthScale n) g d (1+(particles n)^2*g))
    (hd : 1 ≤ d*(1/2)) (ht : 0 ≤ t) (hT : ladder T) :
    ‖(translate (Radius.H W (1-g)) T t - translate (GraphCost.ideal (n+2) g) T t)
      (plusX (n+2))‖ ≤ prefactor d * ratio n g * Real.sqrt (particles n) *
        (1+(g*t/2)/CubicTime.scale n) := by
  have he := G.action p (anisotropic_shift hh hr g) hd ht hT
  rw [show 2*(1/2)*g = g by ring,Radius.G,sub_apply,
    scalar_invariance (H_symm W (1-g)),←ratio_eq] at he
  rwa [sub_apply]

end Angular
end Squeezing.WeakAxis

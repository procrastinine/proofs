module

public import Squeezing.WeakAxisAngularCenter

@[expose] public section

/-!
# Bounds on the common spin register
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


open GraphDynamics
open RotationSpectrum.Magnet (star_norm)
variable (s : Ladders N)

theorem norm_of_form (ht : star T = T) (hc : 0 ≤ c)
    (hh : ∀ v, |expval T v| ≤ c*‖v‖^2) :
    ‖T‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hc
  intro x y hx hy
  have h := (abs_sub (expval T (y+x)) (expval T (y-x))).trans
    (add_le_add (hh _) (hh _))
  rw [form_polarize (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ht),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),←mul_add,
    parallelogram_law_with_norm ℂ y x,hx,hy] at h
  change (⟪T x,y⟫_ℂ).re ≤ c
  have he : (⟪T x,y⟫_ℂ).re = (⟪y,T x⟫_ℂ).re := inner_re_symm (𝕜:=ℂ) _ _
  rw [he]
  linarith [le_abs_self (⟪y,T x⟫_ℂ).re]

theorem record_form (T : Op N) (j l : ℕ) (v : Space N) :
    expval (record s T j l l) v = expval T (mapTo s j l v) := by
  rw [record,expval,expval,mul_apply_eq_comp,mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]

theorem top_norm (hn : 0 < N) (hl : l ≤ N) (ht : star T = T) (hc : 0 ≤ c)
    (hf : ∀ v, jz N v = (spin N l:ℂ) • v → |expval T v| ≤ c*‖v‖^2) :
    ‖record s T (N-l) l l‖ ≤ c := by
  apply norm_of_form _ hc
  · intro v
    rw [record_form]
    refine (hf _ (peak_input s hn hl v).1).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (map_bound s _ _ _) 2) hc
  rw [record,star_mul,star_mul,star_star,ht,mul_assoc]

theorem all_rotational (ht : Rotational T) (hn : 0 < N) (hj : l ≤ j) (hi : j ≤ N-l) :
    record s T j l l = record s T (N-l) l l := by
  have hl : l ≤ N := by omega
  refine Nat.decreasingInduction (m:=j) (n:=N-l)
    (motive:=fun a _ => l ≤ a → record s T a l l = record s T (N-l) l l) ?_ (fun _ => rfl) hi hj
  intro a ha ih hla
  have hs : 0 < step (spin N l) (chargeAt N a) := by
    have h₁ : (l:ℝ) ≤ a := by exact_mod_cast hla
    have h₂ : (a:ℝ)+l < N := by exact_mod_cast (show a+l<N by omega)
    unfold spin GraphEnergy.Gaussian.Balance.site
    exact step_pos (by linarith) (by linarith)
  rw [←rotational_link s ht hn hl hs, ih (by omega)]

theorem axial_charge (W : Mat N) : Commute (jz N) (component Z W) :=
  sub_eq_zero.mp (GraphSpin.Angle.axial W)

theorem record_traceless (W : Mat N) (j k l : ℕ) :
    record s (quad W) j k l = (3:ℂ) • record s (component Z W) j k l -
                            record s (V W W W) j k l := by
  rw [record,record,record,quad,mul_sub,sub_mul,mul_scalar,scalar_mul]

theorem quad_star (W : Mat N) : star (quad W) = quad W := by
  have hv : star (V W W W) = V W W W :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (DiffuseSpin.isotropic W).symmetric
  rw [quad,star_sub _ (V W W W),star_smul _ (component Z W),star_ofNat,
    component_star z_axis,hv]

theorem quad_top_norm (hn : 0 < N) (hl : l ≤ N) (hw : Regular W) :
    ‖record s (quad W) (N-l) l l‖ ≤ 8*l + 2*|aligned W| := by
  apply top_norm s hn hl (quad_star W) (by positivity)
  intro v hv
  have h₁ := axial_top hw hv
  have h₂ := isotropic_top hw hv
  rw [spin,sub_sub_cancel] at h₁ h₂
  rw [quad,eval_sub,show (3:ℂ)=((3:ℝ):ℂ) by norm_num,expval_rsmul]
  have h₃ := abs_le.mp h₁
  have h₄ := abs_le.mp h₂
  have h₅ := abs_le.mp (le_refl |aligned W|)
  rw [abs_le]
  constructor <;> linarith only [h₃.1,h₃.2,h₄.1,h₄.2,
    mul_le_mul_of_nonneg_right h₅.1 (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_right h₅.2 (sq_nonneg ‖v‖)]

theorem iso_top_norm (hn : 0 < N) (hl : l ≤ N) (hw : Regular W) :
    ‖record s (V W W W) (N-l) l l‖ ≤ 2*l + |aligned W| := by
  apply top_norm s hn hl
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (DiffuseSpin.isotropic W).symmetric)
    (by positivity)
  intro v hv
  have h := isotropic_top hw hv
  rw [spin,sub_sub_cancel] at h
  have ht := (abs_sub (expval (V W W W) v - aligned W * ‖v‖^2) (-(aligned W * ‖v‖^2)))
  rw [sub_neg_eq_add,sub_add_cancel,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg ‖v‖)] at ht
  rw [add_mul]
  exact ht.trans (add_le_add h le_rfl)

end Angular
end Squeezing.WeakAxis

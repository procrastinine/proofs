module

public import Squeezing.WeakAxisAngularCurrent
public import Squeezing.WeakAxisPairsMomentMixed
public import Squeezing.WeakAxisWeight

@[expose] public section

/-!
# Combining the two directions of charge transfer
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

open RotationSpectrum.Magnet (star_norm)
variable (π : Fin (r+1) ≃ Fin N)
variable {d : ℝ}

variable (s : Ladders N)
variable {u b' : ℕ}


open Pairs.Filter (weightAt weight_le weight_nn weight_zero weight_step
  window_P outside_step component_norm cutoff)
open GraphDynamics


open Pairs.Filter (window_charge profile_source up_input up_last down_input down_first
  up_charged down_charged)
open ProductEnergy (Charged)
local notation "D₁" => GraphDynamics.shifted N 1
local notation "V₀" => component Z W
local notation "win" => Pairs.Filter.window N


open Pairs.Filter (up down)
local notation "Q₀" => jz N

def price (W : Mat N) (K : Op N) (d : ℝ) (j : ℕ) (v : Space N) :=
  chargeCost W K d j v + chargeAt N j^8/(N:ℝ)^4*‖v‖^2

theorem projected_price (hw : Regular W) (hW : W.IsSymm) (hn : 32 ≤ N) (hK : Rotational K)
    (hcost : ∀ y, expval (links π) y ≤ d*expval K y)
    (hc : C N b' v = v) (ht : T*C N b' = 0 ∨
      ∃ j u, adjacent j u b' ∧ T*C N b' = Pairs.Filter.profile s u b') :
    ‖ad V₀ T v‖^2 ≤ 2^41 * price W K d b' v := by
  have hi : ad V₀ T v = ad V₀ (T*C N b') v := by
    rw [ad_mul,show ad V₀ (C N b') = 0 from sub_eq_zero.mpr
      (C_commute b' (axial_charge W)).symm.eq,mul_zero,add_zero,mul_apply_eq_comp,hc]
  have h₁ := charge_nn π hcost W b' v
  have h₂ : 0 ≤ chargeAt N b'^8/(N:ℝ)^4*‖v‖^2 := by positivity
  rw [hi,price]
  rcases ht with ht|⟨j,u,hu,ht⟩
  · rw [ht,map_zero,zero_apply,norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [ht]
  by_cases hj : central N j
  · exact (core_profile π s hw hW (by omega) hK hcost hj hu hc).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₂) (by positivity))
  linarith only [edge_profile s hw hn hj hu v,h₁,h₂]

def direction (s : Ladders N) (T : Op N) := T = up s ∨ T = down s

theorem direction.source (ht : direction s T) (hb : b' ≤ N) :
    T*C N b' = 0 ∨ ∃ j u, adjacent j u b' ∧ T*C N b' = Pairs.Filter.profile s u b' := by
  rcases ht with rfl|rfl
  · rcases hb.eq_or_lt with rfl|hb
    · exact Or.inl (up_last s)
    exact Or.inr ⟨b', b'+1,Or.inl ⟨rfl,rfl⟩,up_input s hb⟩
  cases b' with
  | zero => exact Or.inl (down_first s)
  | succ j => exact Or.inr ⟨j,j,Or.inr ⟨rfl,rfl⟩,down_input s hb⟩

theorem direction.neutral (ht : direction s T) (W : Mat N) :
    Commute Q₀ (star (ad (component Z W) T)*ad (component Z W) T) := by
  rcases ht with rfl|rfl
  · exact ((up_charged s).perturb (axial_charge W).symm).neutral (GraphCost.axial_symmetric N)
  exact ((down_charged s).perturb (axial_charge W).symm).neutral (GraphCost.axial_symmetric N)

theorem power_charge (j k : ℕ) (v : Space N) :
    (Q₀^k) (C N j v) = ((chargeAt N j:ℂ)^k) • (C N j v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_smul,←mul_apply_eq_comp,C_charge,smul_apply,
      smul_smul,←pow_succ]

theorem charge_eighth (v : Space N) :
    ∑ j ∈ range (N+1), chargeAt N j^8 * ‖C N j v‖^2 = ‖(Q₀^4) v‖^2 := by
  have hs : star Q₀ = Q₀ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (GraphCost.axial_symmetric N)
  have hx : Commute Q₀ (star (Q₀^4)*Q₀^4) := by
    rw [star_pow,hs]
    exact ((Commute.refl _).pow_right 4).mul_right ((Commute.refl _).pow_right 4)
  rw [←neutral_sum hx]
  apply sum_congr rfl
  intro j _
  rw [power_charge,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_pow,←pow_mul,
    Even.pow_abs (by decide : Even (4*2))]


def budget (W : Mat N) (K : Op N) (d : ℝ) (v : Space N) :=
  amplitude W^2 * (expval D₁ v + expval D₁ (Q₀ v)/N) + expval D₁ (D₁ v)/N +
    N*d*expval K (D₁ v) + ‖(Q₀^4) v‖^2/(N:ℝ)^4

theorem sum_price (hK : Rotational K) (W : Mat N) (d : ℝ) (v : Space N) :
    ∑ j ∈ range (N+1), price W K d j (C N j v) = budget W K d v := by
  have hd : Commute Q₀ D₁ := (weight_commute _ (Rotational.total_spin N).z).symm
  have hq : Commute Q₀ K := hK.z.symm
  have hm (j : ℕ) : expval D₁ (C N j (Q₀ v)) = chargeAt N j^2 * expval D₁ (C N j v) := by
    rw [←mul_apply_eq_comp,(C_commute j (Commute.refl Q₀)).eq,C_charge,smul_apply,eval_scaled]
  have he (j : ℕ) : C N j (D₁ v) = D₁ (C N j v) :=
    DFunLike.congr_fun (C_commute j hd).eq v
  rw [budget,←charge_form hd v,←charge_form hd (Q₀ v),←charge_form hd (D₁ v),
    ←charge_form hq (D₁ v),←charge_eighth,Finset.sum_div,Finset.sum_div,Finset.sum_div,
    ←sum_add_distrib,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [price,chargeCost,hm,he]
  ring

theorem total_current (hw : Regular W) (hW : W.IsSymm) (hn : 32 ≤ N) (hK : Rotational K)
    (hcost : ∀ y, expval (links π) y ≤ d*expval K y)
    (ht : direction s T) (v : Space N) :
    ‖ad V₀ T v‖^2 ≤ 2^41 * budget W K d v := by
  rw [←neutral_sum (direction.neutral s ht W),←sum_price hK,mul_sum]
  refine sum_le_sum fun i hi => projected_price π s hw hW hn hK hcost ?_
    (direction.source s ht (Nat.le_of_lt_succ (mem_range.mp hi)))
  exact DFunLike.congr_fun (C_idem N i) v

end Angular
end Squeezing.WeakAxis

module

public import Squeezing.WeakAxisAngularLink

@[expose] public section

/-!
# Adding the spin sectors in a charge step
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


theorem band_quadratic (hT : Band 2 T) (v : Space N) (f : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hh : ∀ k l, k ≤ l+2 → l ≤ k+2 → ‖P N k (T (P N l v))‖^2 ≤ f l) :
    ‖T v‖^2 ≤ 25 * ∑ l ∈ range (N+1), f l := by
  have he : (∑ p ∈ pairs N, entry T (T v) v p.1 p.2) = ‖T v‖^2 := by
    rw [sum_pairs,sum_entry,Ward.norm_square]
    intro l k hl
    have hx : P N l (T (P N k v)) = 0 := DFunLike.congr_fun (hT hl) v
    simp only [GraphDynamics.entry,P_hermitian,hx,inner_zero_right,Complex.zero_re]
  have ht : ∀ p ∈ pairs N, 10 * entry T (T v) v p.1 p.2 ≤
      ‖P N p.1 (T v)‖^2 + 25*f p.2 := by
    intro p hp
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hp
    have hx := sq_nonneg ‖P N p.1 (T v) - (5:ℂ) • P N p.1 (T (P N p.2 v))‖
    rw [norm_sub_sq (𝕜:=ℂ),inner_smul_right,norm_smul,Complex.norm_ofNat,
      mul_pow,RCLike.re_to_complex,show (5:ℂ)=((5:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul,←P_hermitian,P_id] at hx
    unfold GraphDynamics.entry
    linarith only [hx,hh p.1 p.2 h₁ h₂]
  have hm := sum_le_sum ht
  rw [←mul_sum,he,sum_add_distrib,←mul_sum] at hm
  have hl := pair_left (N:=N) (fun l => ‖P N l (T v)‖)
  rw [resolution] at hl
  have hr := pair_right (N:=N) (fun l => Real.sqrt (f l))
  simp only [Real.sq_sqrt (hf _)] at hr
  linarith only [hl,hr,hm]

local notation "D₁" => GraphDynamics.shifted N 1

def chargeCost (W : Mat N) (K : Op N) (d : ℝ) (j : ℕ) (v : Space N) :=
  amplitude W^2 * (1+chargeAt N j^2/N)*expval D₁ v +
    expval D₁ (D₁ v)/N + N*d*expval K (D₁ v)

theorem cost_total (W : Mat N) (hK : Rotational K) (d : ℝ) (j : ℕ) (v : Space N) :
    (∑ l ∈ range (N+1), cost W K d j l (P N l v)) = chargeCost W K d j v := by
  unfold chargeCost
  rw [rotational_form hK (D₁ v),shifted,form_weight,form_weight,
    GraphDynamics.moment,GraphDynamics.moment,mul_sum,Finset.sum_div,mul_sum,
    ←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro l _
  rw [cost,levelCost,P_weight,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
    sq_abs,eval_scaled]
  ring

theorem front_sum (hw : Regular W) (hW : W.IsSymm) (hn : 16 ≤ N) (hK : Rotational K)
    (hcost : ∀ y, expval (links π) y ≤ d*expval K y)
    (hj : central N j) (hu : adjacent j u b') (hc : C N b' v = v) :
    ‖(front s W u b' * Pairs.Filter.window N) v‖^2 ≤
      25 * (2^34 * chargeCost W K d j v) := by
  rw [←cost_total W hK, mul_sum]
  have hband : Band 2 (front s W u b' * Pairs.Filter.window N) :=
    ((current_band s (component_band Z W) u b').scalar _).mul (Pairs.Filter.window_band _)
  refine band_quadratic hband _ _ (fun i => mul_nonneg (by positivity)
    (cost_nn π hcost W j i _)) ?_
  intro k l hi hj'
  have hp : C N b' (P N l v) = P N l v := by
    rw [←mul_apply_eq_comp,←(P_C N l b').eq,mul_apply_eq_comp,hc]
  exact front_bound π s hw hW hn hK hcost hi hj' hj hu hp (P_id l v)

end Angular
end Squeezing.WeakAxis

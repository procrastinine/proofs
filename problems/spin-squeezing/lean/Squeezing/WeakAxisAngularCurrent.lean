module

public import Squeezing.WeakAxisAngularBand
public import Squeezing.WeakAxisPairsFilterEnvelope

@[expose] public section

/-!
# The commutator at each input charge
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


theorem shift_nn (v : Space N) : 0 ≤ expval D₁ v := by
  rw [shifted,form_weight,GraphDynamics.moment]
  exact sum_nonneg fun _ _ => by positivity

theorem cube_cost (hcost : ∀ y, expval (links π) y ≤ d*expval K y)
    (W : Mat N) (j : ℕ) (v : Space N) :
    expval D₁ (D₁ v)/N ≤ chargeCost W K d j v := by
  have h₁ := shift_nn v
  have h₂ := (links_nn π (D₁ v)).trans (hcost _)
  rw [chargeCost, mul_assoc (N:ℝ) d]
  exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem charge_nn (hcost : ∀ y, expval (links π) y ≤ d*expval K y)
    (W : Mat N) (j : ℕ) (v : Space N) : 0 ≤ chargeCost W K d j v :=
  (div_nonneg (shift_nn (D₁ v)) (by positivity)).trans (cube_cost π hcost W j v)

theorem shift_charge (hn : 0 < N) (hu : adjacent j u b') :
    1+chargeAt N j^2/N ≤ 3*(1+chargeAt N b'^2/N) := by
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hx : chargeAt N j^2 ≤ 2*chargeAt N b'^2+2 := by
    rcases hu with ⟨_,rfl⟩|⟨_,rfl⟩
    · nlinarith
    rw [site_next]
    nlinarith [sq_nonneg (chargeAt N j+2)]
  field_simp
  linarith [sq_nonneg (chargeAt N b')]

theorem charge_ratio (hcost : ∀ y, expval (links π) y ≤ d*expval K y)
    (hn : 0 < N) (hu : adjacent j u b') (W : Mat N) (v : Space N) :
    chargeCost W K d j v ≤ 3 * chargeCost W K d b' v := by
  have h₁ := shift_nn v
  have h₂ := (links_nn π (D₁ v)).trans (hcost _)
  unfold chargeCost
  linarith only [mul_le_mul_of_nonneg_left (shift_charge hn hu)
    (show 0 ≤ amplitude W^2*expval D₁ v by positivity),
    div_nonneg (shift_nn (D₁ v)) (Nat.cast_nonneg (α:=ℝ) N),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) h₂]

theorem split_profile (W : Mat N) (u b' : ℕ) :
    (2:ℂ) • ad (component Z W) (Pairs.Filter.profile s u b') =
      front s W u b' * win + (N:ℂ) • (shift s u b' * ad (component Z W) win) := by
  rw [Pairs.Filter.profile,map_smul,ad_mul,front,scalar_mul,ad_eq]
  module

theorem core_profile (hw : Regular W) (hW : W.IsSymm) (hn : 16 ≤ N) (hK : Rotational K)
    (hcost : ∀ y, expval (links π) y ≤ d*expval K y)
    (hj : central N j) (hu : adjacent j u b') (hc : C N b' v = v) :
    ‖ad V₀ (Pairs.Filter.profile s u b') v‖^2 ≤ 2^41 * chargeCost W K d b' v := by
  have hp : 0 < N := by omega
  have h₁ := front_sum π s hw hW hn hK hcost hj hu hc
  have h₂ := cutoff hp hw v
  have ha := charge_ratio π hcost hp hu W v
  have hb := cube_cost π hcost W b' v
  have hs : ‖shift s u b' (ad V₀ win v)‖ ≤ ‖ad V₀ win v‖ :=
    ((shift s u b').le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (shift_norm s _ _))
  have he := congrArg (fun A : Op N => ‖A v‖) (split_profile s W u b')
  simp only [smul_apply,add_apply,(show ∀ x y : Op N, (x*y) v = x (y v) from fun _ _ => rfl),
    norm_smul,Complex.norm_ofNat] at he
  have hx : 2*‖ad V₀ (Pairs.Filter.profile s u b') v‖ ≤
      ‖(front s W u b'*win) v‖ + N*‖ad V₀ win v‖ := by
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hh := pow_le_pow_left₀ (by positivity) hx 2
  have ht := sq_nonneg (‖(front s W u b'*win) v‖ - N*‖ad V₀ win v‖)
  rw [mul_div_assoc] at h₂
  rw [←ad_eq] at h₂
  linarith only [hh,ht,h₁,h₂,ha,hb,charge_nn π hcost W b' v]

theorem window_norm (N : ℕ) : ‖Pairs.Filter.window N‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul,←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Pairs.Filter.window,
    norm_weight,GraphDynamics.moment,←resolution v]
  apply sum_le_sum
  intro l _
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (weight_nn N l) (weight_le N l))

theorem profile_norm (u b' : ℕ) : ‖Pairs.Filter.profile s u b'‖ ≤ (N:ℝ)/2 := by
  rw [Pairs.Filter.profile,norm_smul,norm_div,Complex.norm_natCast,Complex.norm_ofNat]
  exact mul_le_of_le_one_right (by positivity) ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (shift_norm s _ _)).trans (window_norm N)))

theorem edge_profile (hw : Regular W) (hn : 32 ≤ N) (hj : ¬central N j)
    (hu : adjacent j u b') (v : Space N) :
    ‖ad V₀ (Pairs.Filter.profile s u b') v‖^2 ≤
      2^40*(chargeAt N b'^8/(N:ℝ)^4*‖v‖^2) := by
  have hm : ‖ad V₀ (Pairs.Filter.profile s u b')‖ ≤ (N:ℝ)^2 := by
    have hb := component_norm hw
    have hp := profile_norm s u b'
    rw [ad_eq]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    nlinarith only [mul_le_mul hb hp (norm_nonneg _) (by positivity),sq_nonneg (N:ℝ)]
  have ha : (N:ℝ) ≤ 32*|chargeAt N b'| := by
    have h₁ : (32:ℝ) ≤ N := by exact_mod_cast hn
    unfold central at hj
    rcases hu with ⟨_,rfl⟩|⟨_,rfl⟩
    · linarith
    rw [site_next]
    have hx := abs_sub (chargeAt N j + 1) 1
    rw [add_sub_cancel_right,abs_one] at hx
    linarith
  have ht : ((N:ℝ)^2)^2 ≤ 2^40*(chargeAt N b'^8/(N:ℝ)^4) := by
    have hx := pow_le_pow_left₀ (by positivity) ha 8
    rw [mul_pow,Even.pow_abs (by decide : Even 8)] at hx
    have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hx]
  refine (pow_le_pow_left₀ (norm_nonneg _) (((ad _ _).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _))) 2).trans ?_
  rw [mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

end Angular
end Squeezing.WeakAxis

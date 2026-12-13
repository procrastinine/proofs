module

public import Squeezing.WeakAxisAngularProtocol

@[expose] public section

/-!
# A lower bound on the exchange along one ordering of the sites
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


open Radius (separation singletCost)
variable {d γ : ℝ}

/-- A matrix of ordered pairs contributes twice to each unordered bond. -/
def pairExchange (W : Mat N) : Op N :=
  network (fun p : Fin N × Fin N => p.1) Prod.snd (fun p => W p.1 p.2)

theorem pair_rotation (W : Mat N) : Rotational (pairExchange W) :=
  network_rotational _ _ _

theorem pair_symmetric (W : Mat N) : star (pairExchange W) = pairExchange W :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (pair_rotation W).symmetric

theorem pair_aligned (W : Mat N) : pairExchange W (plusX N) = 0 := by
  rw [pairExchange,network,sum_apply]
  refine sum_eq_zero fun e _ => ?_
  rw [smul_apply,singlet_apply]
  change _ • ((1/2:ℂ) • (plusX N - plusX N)) = _
  rw [sub_self,smul_zero,smul_zero]

theorem pair_form (W : Mat N) (v : Space N) :
    expval (pairExchange W) v = singletCost W v := by
  rw [pairExchange,network_form,Fintype.sum_prod_type]
  simp only [singletCost,separation,singlet_form]

theorem pair_absolute (hw : ∀ i j, 0 ≤ W i j) (v : Space N) :
    absoluteEnergy W v = expval (pairExchange W) v := by
  simp only [pair_form,absoluteEnergy,exchangeRow,singletCost,abs_of_nonneg (hw _ _)]

theorem pair_positive (hw : ∀ i j, 0 ≤ W i j) (v : Space N) :
    0 ≤ expval (pairExchange W) v := by
  rw [←pair_absolute hw]
  exact energy_nn _ _

theorem pair_path (π : Fin (r+1) ≃ Fin N) (hw : ∀ i j, 0 ≤ W i j) (hd : 0 ≤ d)
    (h : ∀ i : Fin r, 1 ≤ d * W (π i.castSucc) (π i.succ)) (v : Space N) :
    expval (links π) v ≤ d * expval (pairExchange W) v := by
  let f := fun i j => W i j * separation v i j^2
  have hp (i j : Fin N) : 0 ≤ f i j := mul_nonneg (hw i j) (sq_nonneg _)
  have he : expval (pairExchange W) v = ∑ e : Fin (r+1), ∑ j, f (π e) j := by
    rw [pair_form,singletCost,←Equiv.sum_comp π (fun i => ∑ j, f i j)]
  rw [he,links_eval,Fin.sum_univ_castSucc,mul_add,mul_sum]
  refine (sum_le_sum (fun i (_ : i ∈ univ) => ?_)).trans
    (le_add_of_nonneg_right (mul_nonneg hd (sum_nonneg (fun _ _ => hp _ _))))
  refine (le_mul_of_one_le_left (sq_nonneg _) (h i)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f:=f (π i.castSucc)) (fun j _ => hp _ _) (mem_univ (π i.succ))) hd

theorem graph_of_rows (π : Fin (r+1) ≃ Fin N) (hw : ∀ i j, 0 ≤ W i j)
    (hs : W.IsSymm) (hh : ∀ i, W i i = 0) (hγ : 0 < γ) (hu : γ ≤ 1)
    (hr : ∀ i, ∑ j, W i j = γ) (hd : 0 ≤ d)
    (he : ∀ i : Fin r, 1 ≤ d * W (π i.castSucc) (π i.succ)) :
    Graph (pairExchange W) W γ (d+1) := by
  have hb (i : Fin N) : ∑ j, |W i j| ≤ 1 := by
    simpa only [abs_of_nonneg (hw _ _),hr] using
      (show ∑ j, W i j ≤ 1 by rw [hr]; exact hu)
  have hc (j : Fin N) : ∑ i, |W i j| ≤ 1 := by
    have hx (i : Fin N) : W i j = W j i := hs.apply j i
    simp only [hx]
    exact hb j
  refine ⟨pair_symmetric W,pair_rotation W,pair_aligned W,⟨hh,hb,hc⟩,hs,hγ,hu,
    ?_,r,π,fun v => ?_⟩
  · simp [rowDefect,imbalance,hr,hd]
  rw [pair_absolute hw,add_mul,one_mul]
  exact add_le_add (pair_path π hw hd he v) le_rfl

end Angular
end Squeezing.WeakAxis

module

public import Squeezing.ProductCostActions
public import Squeezing.ProductEnergyQuench

@[expose] public section

/-!
# Mixed-product spin squeezing from three equilibrium moment bounds
-/

noncomputable section
namespace Squeezing.ProductCost

open ChainOperators Conjecture MixedNoise OAT CubicTime PairNoise Parity HybridCasimir
open Mixed hiding output
open Velocity hiding rms
open ProductEnergy TowerIdentity
open Layer.Thermal (Ordered)
open GraphCost (ideal ideal_symmetric ideal_charge ideal_reflection rescale Sharp scale_top)
open DiffuseSpin (product_density output output_centered)
open Filter
open scoped Topology

variable {n N : ℕ} {p a E t : ℝ}

def Action (H : Op N) (p a E t : ℝ) (Z : Op N) :=
  rms (state N p 0) (translate H Z t - translate (ideal N a) Z t) ≤ E*|t|

theorem transfer {H : Op (n+2)} (hH : H.toLinearMap.IsSymmetric)
    (hc : Commute H (jz (n+2))) (hf : ∀ v, allX (n+2) (H v) = H (allX (n+2) v))
    (hp : 0 ≤ p) (hu : p ≤ 1) (ha : a ≠ 0)
    (hx : Action H p a E t (jx (n+2))) (hy : Action H p a E t (jy (n+2))) :
    Transfer (output H p t) p (a*t/2) (4*E/|a|) := by
  have hi := ideal_symmetric (n+2) a
  have hm := ideal_moments n hp hu a t
  obtain ⟨T,hT⟩ := realize (product_density (n+2) hp hu).positive
  have hd := output_centered (by omega) hH hc hf hp hu t
  obtain ⟨hz,hy',hb⟩ := moments T hT hH hc hd
  obtain ⟨_,hv,hs⟩ := moments T hT hi (ideal_charge _ _) (output_centered
    (by omega) hi (ideal_charge _ _) (ideal_reflection _ _) hp hu t)
  refine Transfer.of_vectors hd (T (jz (n+2))) (T (translate H (jy (n+2)) t))
    (T (translate (ideal (n+2) a) (jy (n+2)) t)) hz hy' hb
    (hv.trans hm.2.1) (hs.trans hm.2.2) ?_ ?_
  · rw [←map_sub,hT,rescale ha]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy
      (by norm_num : 0 ≤ (2:ℝ))) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [particles]
    push_cast
    ring
  rw [←hm.1,rescale ha]
  apply (signal_distance H _ hp hu t).trans
  refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (2:ℝ)/((n+2:ℕ):ℝ))).trans_eq ?_
  rw [particles]
  push_cast
  ring

variable {m : ℕ → ℕ} {R : ℕ → ℝ}

theorem protocol {H : ∀ k, Op (m k+2)} (hn : Tendsto m atTop atTop)
    (hp : 0 < p) (hu : p ≤ 1) (ha : a ≠ 0) (hR : Sharp m R)
    (hH : ∀ᶠ k in atTop, (H k).toLinearMap.IsSymmetric)
    (hc : ∀ᶠ k in atTop, Commute (H k) (jz (m k+2)))
    (hf : ∀ᶠ k in atTop, ∀ v, allX (m k+2) (H k v) = H k (allX (m k+2) v))
    (hb : ∀ᶠ k in atTop, ∀ t : ℝ, 0 ≤ t → Action (H k) p a (R k) t (jx (m k+2)) ∧
      Action (H k) p a (R k) t (jy (m k+2))) :
    Family (n:=m) (fun k => output (H k) p) p a (fun k => 4*R k/|a|) := by
  refine ⟨hn,hp,ha,?_,hR.rescale a⟩
  filter_upwards [hH,hc,hf,hb] with k hk hq hf' hv t ht
  exact transfer hk hq hf' hp.le hu ha (hv t ht).1 (hv t ht).2

theorem reference_reflect (N : ℕ) (J a : ℝ) (v : Space N) :
    allX N (reference N J a v) = reference N J a (allX N v) := by
  rw [reference,add_apply,add_apply,map_add,GraphCost.rotational_reflection (rotational N J),
    ideal_reflection]

theorem reference_commute (N : ℕ) (J a : ℝ) :
    Commute (reference N J a) (jz N) :=
  (rotational N J).z.add_left (ideal_charge _ _)

variable {β J b l M r W : ℝ} {T : ∀ k, Op (m k+2)}

/-- The perturbation may depend on size. Its three exponential moments
are evaluated in the easy-plane reference magnet at a fixed temperature. -/
theorem quench (hn : Tendsto m atTop atTop) (ho : Ordered (β*J/2) b)
    (hv : 0 < β*a/2) (hβ : 0 ≤ β) (hl : β < l) (hr : 0 < r)
    (hT : ∀ᶠ k in atTop, (T k).toLinearMap.IsSymmetric)
    (hc : ∀ᶠ k in atTop, Commute (T k) (jz (m k+2)))
    (hf : ∀ᶠ k in atTop, ∀ v, allX (m k+2) (T k v) = T k (allX (m k+2) v))
    (hm : ∀ᶠ k in atTop, Exponential (Pointer.base (reference (m k+2) J a) β) (T k) l M)
    (hp : ∀ᶠ k in atTop, Exponential (Pointer.base (reference (m k+2) J a) β)
      (comm (T k) (raising (m k+2))) r W)
    (hd : ∀ᶠ k in atTop, Exponential (Pointer.base (reference (m k+2) J a) β)
      (comm (T k) (lowering (m k+2))) r W) :
    ∃ C : ℝ, Family (n:=m) (fun k => output (reference (m k+2) J a + T k) (2*b))
      (2*b) a (fun _ => C) := by
  obtain ⟨E,he⟩ := uniform_product ho hv hβ hl hr M W
  have ha : a ≠ 0 := by intro hz; rw [hz,mul_zero,zero_div] at hv; exact hv.false
  have hs : Sharp m (fun _ => E) :=
    (tendsto_const_nhds (x:=E)).div_atTop (Real.tendsto_sqrt_atTop.comp (scale_top hn))
  refine ⟨4*E/|a|,protocol (H:=fun k => reference (m k+2) J a + T k) hn (by linarith only [ho.radius]) (by linarith only [ho.bound])
    ha hs ?_ ?_ ?_ ?_⟩
  · exact hT.mono fun _ hk => (reference_symmetric _ _ _).add hk
  · exact hc.mono fun _ hk => (reference_commute _ _ _).add_left hk
  · filter_upwards [hf] with k hk v
    rw [add_apply,add_apply,map_add,reference_reflect,hk]
  filter_upwards [hT,hc,hm,hp,hd] with k hk ht hm' hp' hd' t _
  exact he (by omega) (T k) hk ht hm' hp' hd' t

end Squeezing.ProductCost

module

public import Squeezing.RadiusDomain

@[expose] public section

/-!
# A summable tail for all averaging rows outside a local box
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

namespace Cells
open GraphEnergy.Torus (Point step step_neg interval interval_size point_card)
variable {D L s M R n u k : ℕ}


open Transfer

def cost (D : ℕ) := ∑' a : ℕ, (((a:ℝ)+1)^D / 2^a)

theorem cost_nn (D : ℕ) : 0 ≤ cost D := tsum_nonneg fun _ => by positivity

theorem cost_bound (D L : ℕ) :
    ∑ a ∈ Finset.range (L+1), (((a:ℝ)+1)^D / 2^a) ≤ cost D := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one D
    (by norm_num : ‖(1/2:ℝ)‖ < 1)
  have ht : Summable (fun a : ℕ => ((a:ℝ)+1)^D / 2^a) := by
    apply (((summable_nat_add_iff 1).mpr hs).mul_left (2:ℝ)).congr
    intro a
    push_cast
    rw [pow_succ,one_div,inv_pow,div_eq_mul_inv]
    ring
  exact ht.sum_le_tsum _ (fun i _ => by positivity)

theorem dist_bound (x y : Sites D L s) : dist x y ≤ L :=
  dist_le.mpr fun _ => (min_le_left _ _).trans (Fin.isLt _).le

def reach (k a R : ℕ) := (3*(k+a)+5)*R

theorem first_shell {r : ℕ} (hr : 5*(k*R) < r) (hl : r ≤ L) (hk : 0 < k) (hR : 0 < R) :
    ∃ a ∈ Finset.range (L+1), (3*(k+a)+2)*R < r ∧ r ≤ reach k a R := by
  let p := fun a => r ≤ reach k a R
  have hL : p L := hl.trans ((show L ≤ 3*(k+L)+5 by omega).trans
    (Nat.le_mul_of_pos_right _ hR))
  have hx : ∃ a, p a := ⟨L,hL⟩
  let a := Nat.find hx
  have he : a ≤ L := Nat.find_min' hx hL
  refine ⟨a,Finset.mem_range.mpr (by omega),?_,Nat.find_spec hx⟩
  by_cases hz : a = 0
  · rw [hz,Nat.add_zero]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_right R (show 3*k+2 ≤ 5*k by omega)).trans_eq
      (Nat.mul_assoc 5 k R)) hr
  have hh : ¬p (a-1) := Nat.find_min hx (show a-1 < a by omega)
  rw [show 3*(k+a)+2 = 3*(k+(a-1))+5 by omega]
  exact lt_of_not_ge hh

def shellError (k a : ℕ) (K t : ℝ) := 4*K*envelope (16*K) (k+a) t

theorem shellError_nn (k a : ℕ) (hK : 0 < K) (t : ℝ) :
    0 ≤ shellError k a K t := mul_nonneg (by positivity) (envelope_nonneg _ _ _)

def tail (e : Fin N ≃ Sites D L s) (R k : ℕ) (K t : ℝ) (i j : Fin N) :=
  ∑ a ∈ Finset.range (L+1), if dist (e i) (e j) ≤ reach k a R then shellError k a K t else 0

theorem tail_nn (e : Fin N ≃ Sites D L s) (R k : ℕ) (hK : 0 < K) (t : ℝ) (i j : Fin N) :
    0 ≤ tail e R k K t i j := by
  refine Finset.sum_nonneg fun a _ => ?_
  split
  · exact shellError_nn _ _ hK _
  exact le_rfl

theorem reach_le (a R : ℕ) (hk : 0 < k) :
    reach k a R ≤ 8*(k*R)*(a+1) := by
  have he : 3*(k+a)+5 ≤ 8*k*(a+1) := by
    nlinarith only [hk,Nat.le_mul_of_pos_left a hk]
  exact (Nat.mul_le_mul_right R he).trans_eq (by ring)

def tailBound (D R s k : ℕ) (K t : ℝ) :=
  32^D * slots D (k*R) s * (4*K*envelope (16*K) k t) * cost D

theorem tailBound_nn (D R s k : ℕ) (hK : 0 < K) (t : ℝ) :
    0 ≤ tailBound D R s k K t := by
  unfold tailBound
  have := cost_nn D
  have := envelope_nonneg (16*K) k t
  positivity

variable [NeZero L] [NeZero s] {t : ℝ}

theorem sum_tail (e : Fin N ≃ Sites D L s) (i : Fin N) (hk : 0 < k) (hR : 0 < R)
    (hK : 0 < K) (t : ℝ) :
    ∑ j, tail e R k K t i j ≤ tailBound D R s k K t := by
  unfold tail tailBound
  have he := envelope_nonneg (16*K) k t
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost_bound D L) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hr : 0 < reach k a R := by unfold reach; positivity
  have hi : (4*↑(reach k a R):ℝ) ≤ 32*(k*R:ℕ)*((a:ℝ)+1) := by
    have hh : (reach k a R:ℝ) ≤ 8*((k*R:ℕ):ℝ)*((a:ℝ)+1) := by exact_mod_cast reach_le a R hk
    linarith only [hh]
  have hu := (near_bound e hr i).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hi D) (by positivity))
  refine (mul_le_mul_of_nonneg_right hu (shellError_nn k a hK t)).trans_eq ?_
  rw [shellError,envelope,envelope,slots,pow_add,mul_pow,mul_pow]
  push_cast
  ring

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem tail_dominates (P : Walk D R s ι) (Q : Walk D R s κ) (e : Fin N ≃ Sites D L s)
    (ha : Averages (P.kernel e) d) (hb : Mixer (Q.kernel e) Δ K)
    {i j : Fin N} (hi : 5*(k*R) < dist (e i) (e j)) (hk : 0 < k)
    (hR : 0 < R) (ht : 0 ≤ t) :
    ‖occ i (signal (P.kernel e) (Q.kernel e) Δ t j)‖ ≤ tail e R k K t i j := by
  obtain ⟨a,ha',hl,hu⟩ := first_shell hi (dist_bound _ _) hk hR
  refine (distant P Q e ha hb hl ht).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (f:=fun a =>
    if dist (e i) (e j) ≤ reach k a R then shellError k a K t else 0)
    (fun a _ => ?_) ha')
  · rw [ite_eq_left hu]
    exact le_rfl
  split
  · exact shellError_nn _ _ hb.positive _
  exact le_rfl

end Cells
end Squeezing.Radius

module

public import Squeezing.WeakAxisPairsMomentQuench
public import Squeezing.WeakAxisSpin
public import Squeezing.RadiusSupport

@[expose] public section

/-!
# Charge moments on the projected state

After k applications of the charge the polarized vector has at most
k reversals. The transverse spin estimate then gives a factorial
bound on all even moments, which survives every charge preserving
contraction.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Pairs
open Radius (occ occ_star occ_eval occ_sq occ_nn occ_commute number number_eval number_nn move)
open GibbsSymmetry (mul_scalar scalar_mul)
variable {W : Mat N} {i j k l : Fin N} {ℓ : ℝ}


namespace Moment
open GraphDynamics
open GraphSpin (P P_hermitian P_commute Band)
variable {H K : Op N} {C : ℝ}

open Radius (Low)
open Shell (below below_norm below_commute)
variable {ι : Type*} [Fintype ι] {B : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}
  {U : Op N}

theorem charge_step {x : ℝ} (hv : Low x v) : Low (x+1) (jz N v) := by
  rw [z_halfSpin,Radius.site_sum,sum_apply]
  exact Low.sum hv.z

theorem charge_support (N k : ℕ) : Low k (((jz N)^k) (plusX N)) := by
  induction k with
  | zero => simpa only [Nat.cast_zero,pow_zero,one_apply_eq_self] using Radius.low_plus N
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,Nat.cast_succ]
    exact charge_step ih

theorem initial_moment (N k : ℕ) :
    ‖((jz N)^k) (plusX N)‖^2 ≤ (k.factorial:ℝ)*N^k := by
  induction k with
  | zero => simp [one_apply_eq_self,plusX_norm]
  | succ k ih =>
    let w := ((jz N)^k) (plusX N)
    have hh : expval (count N) w ≤ (1+(k:ℝ))*‖w‖^2 := by
      refine (re_inner_le w (count N w)).trans ?_
      exact (mul_le_mul_of_nonneg_left
        ((charge_support N k).M_norm zero_le_one (Nat.cast_nonneg _)) (norm_nonneg _)).trans_eq
          (by change ‖w‖*((1+(k:ℝ))*‖w‖) = _; ring)
    rw [pow_succ' (jz N) k,mul_apply_eq_comp,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ (N:ℝ) k]
    refine ((le_add_of_nonneg_left (sq_nonneg ‖jy N w‖)).trans (linear_norm w)).trans ?_
    refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ?_
    change ‖w‖^2 ≤ _ at ih
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1+(k:ℝ)))
      (Nat.cast_nonneg (α:=ℝ) N)).trans_eq (by ring)

theorem contraction {T : Op N} (hc : Commute (jz N) T)
    (ht : ∀ y, ‖T y‖ ≤ ‖y‖) (k : ℕ) :
    ‖((jz N)^k) (T (plusX N))‖^2 ≤ (k.factorial:ℝ)*N^k := by
  rw [←mul_apply_eq_comp,(hc.pow_left k).eq,mul_apply_eq_comp]
  exact (pow_le_pow_left₀ (norm_nonneg _) (ht _) 2).trans (initial_moment N k)

theorem projected_charge (he : ∀ i, H (B i) = (E i:ℂ) • B i)
    (hz : Commute H (jz N)) (hu : U ∈ unitary (Op N)) (hq : Commute (jz N) U)
    (hv : v = U (below B E h (plusX N))) (k : ℕ) :
    ‖((jz N)^k) v‖^2 ≤ (k.factorial:ℝ)*N^k := by
  have ht : ∀ y, ‖(U*below B E h) y‖ ≤ ‖y‖ := by
    intro y
    rw [mul_apply_eq_comp,Velocity.Pointer.unit_norm hu]
    exact below_norm B E h y
  rw [hv,←mul_apply_eq_comp U (below B E h)]
  exact contraction (hq.mul_right (below_commute he h hz).symm) ht k
end Moment

end Pairs
end Squeezing.WeakAxis

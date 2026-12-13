module

public import Squeezing.WeakAxisPairsMomentGraph
public import Squeezing.WeakAxisAngularDiagonal
public import Squeezing.FieldGroundAligned
public import Squeezing.VelocityPointerProbe

@[expose] public section

/-!
# Projected states after arbitrary energy and charge preserving evolution

For a weighted graph the diagonal interaction estimate follows from
the spin representation. The conditions on a state in the low energy
subspace are preserved by any unitary that conserves both energy
and charge.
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

open Shell (below below_mean below_norm below_bound below_commute)
open Velocity.Pointer (unit_norm)
variable {r : ℕ} {γ : ℝ}
  {ι : Type*} [Fintype ι] {B : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}
  {R d L Λ : ℝ} {U : Op N}

theorem graph (q : Fin (r+1) ≃ Fin N) (hw : Regular W)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hg : 0 < g) (hC : 0 < C) (hs : 10*g*C ≤ 1)
    (hk : ∀ v, expval (links q) v + absoluteEnergy W v ≤ C*expval K v)
    (hK : Rotational K) (hgen : H = K + (g:ℂ) • component Z W) :
    Data H K (8*(N:ℝ)^2*C) (6*g*(1+rowDefect W γ+2*N*Real.sqrt (10*g*C)))
      (g*(16+rowDefect W γ)) := by
  have hp := defect_nn W γ
  exact Data.graph q hw hγ hγ' hg hC hs hk hK hgen (by positivity)
    (Angular.diagonal (q 0).pos hw (by rwa [abs_of_nonneg hγ]))

theorem commute_norm (hu : U ∈ unitary (Op N)) (hc : Commute H U) (v : Space N) :
    ‖H (U v)‖ = ‖H v‖ := by
  rw [←mul_apply_eq_comp,hc.eq,mul_apply_eq_comp,unit_norm hu]

theorem commute_mean (hu : U ∈ unitary (Op N)) (hc : Commute H U) (v : Space N) :
    expval H (U v) = expval H v := by
  have hs : star U * U = 1 := hu.1
  rw [expval,←mul_apply_eq_comp,hc.eq,mul_apply_eq_comp,
    ←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.star_eq_adjoint,
    ←mul_apply_eq_comp,hs,one_apply_eq_self]
  rfl

theorem charge_bound (he : ∀ i, H (B i) = (E i:ℂ) • B i)
    (hz : Commute H (jz N)) (h : ℝ) :
    ‖jz N (below B E h (plusX N))‖^2/N ≤ 1 := by
  rw [←mul_apply_eq_comp,(below_commute he h hz).symm.eq,mul_apply_eq_comp]
  have hq := (FieldGround.saturated_moments (plusX_norm N) (FieldGround.aligned_mean N)).2.2.2
  have ht := pow_le_pow_left₀ (norm_nonneg _) (below_norm B E h (jz N (plusX N))) 2
  rw [hq] at ht
  by_cases hn : N = 0
  · simp [hn]
  rw [div_le_one (by positivity)]
  linarith only [ht,Nat.cast_nonneg (α:=ℝ) N]

theorem Data.projected (s : Data H K R a d)
    (he : ∀ i, H (B i) = (E i:ℂ) • B i) (hz : Commute H (jz N))
    (ho : expval H (plusX N) = 0) (hu : U ∈ unitary (Op N))
    (hc : Commute H U) (hq : Commute (jz N) U)
    (hv : v = U (below B E h (plusX N)))
    (hl : ‖H (below B E h (plusX N))‖ ≤ Λ)
    (hL : 1 ≤ L) (ha : R*(a+d) ≤ L) (hΛ : R*Λ ≤ L)
    (hh : 0 ≤ h) (hR : 1 ≤ R*h) (hs : a+d ≤ h)
    (hd : d*N ≤ R*h^2) :
    expval K v ≤ a ∧ expval (shifted N 1) v ≤ 1+R*a ∧
    ‖shifted N 1 v‖ ≤ 10*L ∧ ‖shifted N 1 (H v)‖ ≤ 16*h*L ∧
    expval K (shifted N 1 v) ≤ 720*h*L^2 ∧
    expval (shifted N 1) (shifted N 1 v) ≤ 820*R*h*L^2 := by
  subst v
  refine s.moments ?_ ?_ ?_ ?_ hL ha hΛ hh hR hs hd ?_
  · rw [unit_norm hu]
    exact (below_norm B E h _).trans_eq (plusX_norm N)
  · rw [commute_mean hu hc]
    exact (below_mean he hh _).trans_eq ho
  · rw [commute_norm hu hq]
    exact charge_bound he hz h
  · rwa [commute_norm hu hc]
  · have hlo : ∀ v : Space N, -h*‖v‖^2 ≤ expval H v := by
      intro v
      exact (mul_le_mul_of_nonneg_right (by linarith only [hs,s.diagonal] : -h ≤ -a)
        (sq_nonneg _)).trans (s.lower_bound v)
    have hc' := below_commute he h (Commute.refl H)
    rw [←mul_apply_eq_comp H U,hc.eq,mul_apply_eq_comp,commute_norm hu hc,unit_norm hu,
      ←mul_apply_eq_comp H (below B E h),hc'.symm.eq,mul_apply_eq_comp]
    exact below_bound he hh hlo _
end Moment

end Pairs
end Squeezing.WeakAxis

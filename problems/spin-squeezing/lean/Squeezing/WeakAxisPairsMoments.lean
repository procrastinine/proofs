module

public import Squeezing.WeakAxisPairsMomentScale

@[expose] public section

/-!
# Higher moments of the total spin deficit

Write D for one plus the loss of total spin. The estimates below
control D, the energy of the state weighted by D, and the third
moment of D. No commutation of D with the full Hamiltonian is assumed.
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

variable {R d L Λ : ℝ}
namespace Data
variable (s : Data H K R a d)
include s

theorem weighted_bound (hv : ‖v‖ ≤ 1) (he : expval H v ≤ 0)
    (hq : ‖jz N v‖^2/N ≤ 1) (hL : 1 ≤ L) (hh : 0 ≤ h) (ha : a+d ≤ h)
    (hx : ‖shifted N 1 v‖ ≤ 10*L) (hy : ‖shifted N 1 (H v)‖ ≤ 16*h*L) :
    expval K (shifted N 1 v) ≤ 720*h*L^2 := by
  have hL' : 0 ≤ L := zero_le_one.trans hL
  have hp := s.offset
  have hd := s.diagonal
  have hn : ‖v‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hdv : expval (shifted N 1) v ≤ 10*L := by
    exact ((re_inner_le v (shifted N 1 v)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hv)).trans hx
  have hu : expval K v+a*‖v‖^2+d*(expval (shifted N 1) v + ‖jz N v‖^2/N) ≤ 13*h*L^2 := by
    have he' : 10*L+1 ≤ 11*L^2 := by nlinarith
    have hm : (1:ℝ) ≤ L^2 := by nlinarith
    linarith only [(s.mean hv he).1,mul_le_mul_of_nonneg_left hn hp,
      mul_le_mul_of_nonneg_left ((add_le_add hdv hq).trans he') hd,
      mul_le_mul_of_nonneg_left hm hp,mul_le_mul_of_nonneg_right ha (sq_nonneg L),
      mul_nonneg hp (sq_nonneg L),mul_nonneg hd (sq_nonneg L)]
  have hu' := mul_le_mul hx hy (norm_nonneg _) (by positivity)
  have hq' := mul_le_mul (show a ≤ h by linarith)
    (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _) hh
  linarith only [s.weighted v,hu,hu',hq',mul_nonneg hh (sq_nonneg L)]

theorem moments (hv : ‖v‖ ≤ 1) (he : expval H v ≤ 0)
    (hq : ‖jz N v‖^2/N ≤ 1) (hl : ‖H v‖ ≤ Λ)
    (hL : 1 ≤ L) (ha : R*(a+d) ≤ L) (hΛ : R*Λ ≤ L)
    (hh : 0 ≤ h) (hR : 1 ≤ R*h) (hs : a+d ≤ h)
    (hd : d*N ≤ R*h^2) (hu : ‖H (H v)‖ ≤ h*‖H v‖) :
    expval K v ≤ a ∧ expval (shifted N 1) v ≤ 1+R*a ∧
    ‖shifted N 1 v‖ ≤ 10*L ∧ ‖shifted N 1 (H v)‖ ≤ 16*h*L ∧
    expval K (shifted N 1 v) ≤ 720*h*L^2 ∧
    expval (shifted N 1) (shifted N 1 v) ≤ 820*R*h*L^2 := by
  have hr := s.scale
  have hx := s.selected hv he hq hl hL ha hΛ
  have hy : ‖shifted N 1 (H v)‖ ≤ 16*h*L := by
    refine (s.restricted hh hR hs hd hu).trans ?_
    linarith only [mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hl hr).trans hΛ) hh]
  have hk := s.weighted_bound hv he hq hL hh hs hx hy
  refine ⟨(s.mean hv he).1,(s.mean hv he).2,hx,hy,hk,?_⟩
  linarith only [s.deficit (shifted N 1 v),pow_le_pow_left₀ (norm_nonneg _) hx 2,
    mul_le_mul_of_nonneg_left hk hr,mul_le_mul_of_nonneg_right hR (sq_nonneg L)]

end Data
end Moment

end Pairs
end Squeezing.WeakAxis

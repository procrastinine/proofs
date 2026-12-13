module

public import Squeezing.WeakAxisPairsMomentForm
public import Squeezing.HomogeneousStability

@[expose] public section

/-!
# Bounds on the second moment at two energy scales

For a selected state one can use both its small charge fluctuations
and the norm of the Hamiltonian acting on it. On the full energy
subspace only a uniform bound on charge is needed.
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

theorem crude_charge (v : Space N) :
    ‖jz N v‖^2/N ≤ N*‖v‖^2 := by
  by_cases hn : N = 0
  · simp [hn]
  have hu : ‖jz N v‖ ≤ (N:ℝ)*‖v‖ :=
    ((jz N).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((Homogeneous.Stability.norm_z N).trans (by linarith only [Nat.cast_nonneg (α:=ℝ) N]))
      (norm_nonneg _))
  apply (div_le_iff₀ (show (0:ℝ) < N by positivity)).mpr
  exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq (by ring)

theorem solve_small {x y : ℝ} (hy : 0 ≤ y) (he : x^2 ≤ 4*y*x+40*y^2) : x ≤ 10*y := by
  by_contra! hn
  nlinarith only [he,mul_lt_mul_of_pos_left hn (show 0 < x+6*y by linarith),
    sq_nonneg y]

theorem solve_large {x y : ℝ} (hy : 0 ≤ y) (he : x^2 ≤ 4*y*x+120*y^2) : x ≤ 16*y := by
  by_contra! hn
  nlinarith only [he,mul_lt_mul_of_pos_left hn (show 0 < x+12*y by linarith),
    sq_nonneg y]

namespace Data
variable (s : Data H K R a d)
include s

theorem selected (hv : ‖v‖ ≤ 1) (he : expval H v ≤ 0)
    (hq : ‖jz N v‖^2/N ≤ 1) (hl : ‖H v‖ ≤ Λ)
    (hL : 1 ≤ L) (ha : R*(a+d) ≤ L) (hΛ : R*Λ ≤ L) :
    ‖shifted N 1 v‖ ≤ 10*L := by
  have hr := s.scale
  have hd := s.diagonal
  have hp := s.offset
  have hL' : 0 ≤ L := zero_le_one.trans hL
  have hn : ‖v‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hv 2
  have h₁ : (1+R*a)*‖v‖+2*R*‖H v‖ ≤ 4*L := by
    linarith only [hL,ha,hΛ,mul_nonneg hr hd,mul_le_mul_of_nonneg_left hl hr,
      mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+R*a by positivity)]
  have h₂ : expval K v+a*‖v‖^2+d*(‖v‖^2+‖jz N v‖^2/N) ≤ 2*(a+d) := by
    linarith only [(s.mean hv he).1,mul_le_mul_of_nonneg_left hn hp,
      mul_le_mul_of_nonneg_left (add_le_add hn hq) hd]
  apply solve_small hL'
  linarith only [s.square v,mul_le_mul_of_nonneg_right h₁ (norm_nonneg (shifted N 1 v)),
    mul_le_mul_of_nonneg_left h₂ hr,ha,mul_le_mul_of_nonneg_left hL hL']

theorem restricted (hh : 0 ≤ h) (hR : 1 ≤ R*h) (ha : a+d ≤ h)
    (hd : d*N ≤ R*h^2) (hv : ‖H v‖ ≤ h*‖v‖) :
    ‖shifted N 1 v‖ ≤ 16*(R*h)*‖v‖ := by
  have hr := s.scale
  have h₀ := s.diagonal
  have hp := s.offset
  have h₁ : (1+R*a)*‖v‖+2*R*‖H v‖ ≤ 4*(R*h*‖v‖) := by
    have hl : a ≤ h := by linarith
    linarith only [mul_le_mul_of_nonneg_right hR (norm_nonneg v),
      mul_le_mul_of_nonneg_left hv hr,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hr) (norm_nonneg v)]
  have he : expval H v ≤ h*‖v‖^2 :=
    ((re_inner_le v (H v)).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg v))).trans_eq
      (by ring)
  have h₂ : expval K v+a*‖v‖^2+d*(‖v‖^2+‖jz N v‖^2/N) ≤ 6*(R*h^2)*‖v‖^2 := by
    have hl : 2*h+2*a+d + d*N ≤ 6*(R*h^2) := by
      linarith only [ha,hd,h₀,hh,mul_le_mul_of_nonneg_right hR hh]
    linarith only [s.lower v,he,mul_le_mul_of_nonneg_left (crude_charge v) h₀,
      mul_le_mul_of_nonneg_right hl (sq_nonneg ‖v‖)]
  rw [mul_assoc 16]
  apply solve_large (by positivity)
  linarith only [s.square v,mul_le_mul_of_nonneg_right h₁ (norm_nonneg (shifted N 1 v)),
    mul_le_mul_of_nonneg_left h₂ hr]

end Data
end Moment

end Pairs
end Squeezing.WeakAxis

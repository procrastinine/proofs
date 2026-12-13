module

public import Squeezing.WeakAxisPairsShell
public import Squeezing.WeakAxisPairsCoercive
public import Squeezing.WeakAxisPairsDiameter

@[expose] public section

/-!
# Low and high energy bounds for the polarized quench

The path ordering is arbitrary and does not have to follow a
geometrically straight line. Its singlet cost and the one from the
absolute axial weights are measured against the physical exchange
Hamiltonian.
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


namespace Shell
open Velocity (spectral spectral_coeff spectral_level spectral_sq spectral_move)
variable {ι : Type*} [Fintype ι] {H : Op N}
  {B : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ} {A : ℝ}

variable {r : ℕ} {γ C : ℝ} {K : Op N}

theorem graph_trace (q : Fin (r+1) ≃ Fin N) (hw : Regular W) (hh : 0 < h)
    (hn : 1/Real.sqrt h ≤ N) (hC : 1 ≤ C)
    (ho : H (plusX N) = (g:ℂ) • component Z W (plusX N))
    (hk : ∀ v, expval (links q) v ≤ C*(2*expval H v+h*‖v‖^2)) (v : Space N) :
    ‖⟪v,H (plusX N)⟫_ℂ‖^2 ≤
      (C*g^2*N/Real.sqrt h)*(h*‖v‖^2+expval H v) := by
  have hs := Real.sqrt_pos.mpr hh
  have hl := polarized_trace hw q (by positivity) hn v
  rw [ho,inner_smul_right,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine (mul_le_mul_of_nonneg_left hl (sq_nonneg g)).trans ?_
  have he : ‖v‖^2/(1/Real.sqrt h) = (1/Real.sqrt h)*(h*‖v‖^2) := by
    field_simp
    rw [Real.sq_sqrt hh.le]
  rw [he,←mul_add]
  have hu : h*‖v‖^2+expval (links q) v ≤ 2*C*(h*‖v‖^2+expval H v) := by
    linarith only [hk v,mul_le_mul_of_nonneg_right hC (show 0 ≤ h*‖v‖^2 by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)) (sq_nonneg g)).trans_eq
      (by ring)

theorem graph (q : Fin (r+1) ≃ Fin N) (hw : Regular W) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hg : 0 < g) (hC : 1 ≤ C) (hs : 10*g*C ≤ 1)
    (hk : ∀ v, expval (links q) v + absoluteEnergy W v ≤ C*expval K v)
    (ho : K (plusX N) = 0) (hgen : H = K + (g:ℂ) • component Z W)
    (he : ∀ i, H (B i) = (E i:ℂ) • B i)
    (hh : 0 < h) (hn : 1/Real.sqrt h ≤ N)
    (ha : 6*g*(1+rowDefect W γ+2*N*Real.sqrt (10*g*C)) ≤ h) :
    ‖H (below B E h (plusX N))‖^2 + h^2*‖plusX N-below B E h (plusX N)‖^2 ≤
      2*C*g^2*N*Real.sqrt h := by
  have hp : 0 < C := by linarith
  have hz : H (plusX N) = (g:ℂ) • component Z W (plusX N) := by
    rw [hgen,add_apply,ho,zero_add,smul_apply]
  have hl (v : Space N) : expval (links q) v ≤ C*(2*expval H v+h*‖v‖^2) := by
    refine (le_add_of_nonneg_right (energy_nn W v)).trans ((hk v).trans
      (mul_le_mul_of_nonneg_left ?_ hp.le))
    rw [hgen]
    exact (coercive q hw hγ hγ' hg hp hs (hk v)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha (sq_nonneg _)))
  refine (bound_both he hh (by positivity) (graph_trace q hw hh hn hC hz hl)).trans_eq ?_
  have ht := Real.sqrt_pos.mpr hh
  field_simp
  rw [Real.sq_sqrt hh.le,mul_comm h]

end Shell

end Pairs
end Squeezing.WeakAxis

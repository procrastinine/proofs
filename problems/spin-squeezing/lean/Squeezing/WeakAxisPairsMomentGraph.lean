module

public import Squeezing.WeakAxisPairsMoments
public import Squeezing.WeakAxisPairsShellMean

@[expose] public section

/-!
# From graph assumptions to the deficit estimates

The comparison with a path fixes the scale for the exchange energy
and the positive shift of the Hamiltonian. Only an upper form bound
on the diagonal axial blocks remains as an input.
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

variable {r : ℕ} {γ B : ℝ}

theorem Data.graph (q : Fin (r+1) ≃ Fin N) (hw : Regular W)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hg : 0 < g) (hC : 0 < C) (hs : 10*g*C ≤ 1)
    (hk : ∀ v, expval (links q) v + absoluteEnergy W v ≤ C*expval K v)
    (hK : Rotational K) (hgen : H = K + (g:ℂ) • component Z W)
    (hB : 0 ≤ B)
    (hd : ∀ l (v : Space N), P N l v = v →
      expval (component Z W) v ≤ B*((l+1)*‖v‖^2 + ‖jz N v‖^2/N)) :
    Data H K (8*(N:ℝ)^2*C) (6*g*(1+rowDefect W γ+2*N*Real.sqrt (10*g*C))) (g*B) := by
  have hc := GraphSpin.rotational_commute hK
  have hp := defect_nn W γ
  refine ⟨by positivity,by positivity,by positivity,?_,?_,hc,
    fun v => comparable_nn q hC (hk v),?_,?_,?_⟩
  · rw [hgen]
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    have he : star K = K := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hK.symmetric
    change star (K+(g:ℂ) • component Z W) = _
    rw [star_add K _,he,star_smul _ (component Z W),component_star z_axis,
      Complex.star_def,Complex.conj_ofReal]
  · rw [hgen]
    exact ((Band.invariant hc).mono (by decide : 0 ≤ 2)).add ((component_band Z W).scalar _)
  · intro v
    rw [hgen]
    exact coercive q hw hγ hγ' hg hC hs (hk v)
  · intro v
    have he := (le_add_of_nonneg_right (energy_nn W v)).trans (hk v)
    rw [mul_assoc (8*(N:ℝ)^2)]
    exact (loss_path q v).trans (mul_le_mul_of_nonneg_left he (by positivity))
  · intro l v hv
    rw [hgen,form_add,expval_rsmul,mul_assoc g B]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hd l v hv) hg.le)
end Moment

end Pairs
end Squeezing.WeakAxis

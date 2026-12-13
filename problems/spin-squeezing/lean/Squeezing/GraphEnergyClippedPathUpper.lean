module

public import Squeezing.GraphEnergyClippedPathLower
public import Squeezing.RadiusSandwich

@[expose] public section

/-!
# Upper bound from the complementary transverse direction

The sum of the two orthogonal transverse bond observables is bounded
by the number of spins opposite to the polarization. Applying the
one-sided estimate to the complement gives both signs.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture QuarticThermal
open scoped ComplexConjugate InnerProductSpace

namespace Path
variable {N r : ℕ} {v : Space N} {i j : Fin N} {y z : ℝ}


theorem field_pair_sum (h : y^2+z^2=1) (i j : Fin N) :
    field y z i * field y z j + field (-z) y i * field (-z) y j =
      site Y i * site Y j + site Z i * site Z j := by
  have he : ((y:ℂ)^2+(z:ℂ)^2) = 1 := by exact_mod_cast h
  conv =>
    rhs
    rw [← one_smul ℂ (site Y i * site Y j + site Z i * site Z j),←he]
  simp only [field,add_mul,mul_add,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,
    Complex.ofReal_neg]
  module

theorem x_lower (i j : Fin N) (v : Space N) :
    1/4 * ‖v‖^2 - expval (site X i * site X j) v ≤
      (expval (Radius.occ i) v + expval (Radius.occ j) v)/2 := by
  have he : site X i * site X j =
      ((1/4:ℝ):ℂ) • (1:Op N) - ((1/2:ℝ):ℂ) • (Radius.occ i + Radius.occ j)
      + Radius.occ i * Radius.occ j := by
    simp only [Radius.occ,sub_mul,mul_sub,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,
      one_mul,mul_one]
    push_cast
    module
  rw [he,form_add,eval_sub,expval_rsmul,expval_rsmul,eval_one,form_add]
  linarith only [Radius.occ_positive i j v]

theorem pair_upper (h : y^2+z^2=1) (hij : i ≠ j) (v : Space N) :
    expval (field y z i * field y z j) v + expval (field (-z) y i * field (-z) y j) v ≤
      (expval (Radius.occ i) v + expval (Radius.occ j) v)/2 := by
  rw [←form_add,field_pair_sum h,form_add]
  have hp := Radius.separation_dot v i j
  rw [ite_eq_right hij,add_zero] at hp
  linarith only [hp,sq_nonneg (Radius.separation v i j),x_lower i j v]

theorem pair_total (q : Fin (r+1) ↪ Fin N) (h : y^2+z^2=1) (v : Space N) :
    bonds q v y z + bonds q v (-z) y ≤ depleted q v := by
  rw [bonds,bonds,←sum_add_distrib]
  have hn (e : Fin r) : q e.castSucc ≠ q e.succ :=
    q.injective.ne (Fin.ne_of_val_ne (by simp))
  refine (sum_le_sum (s := univ) (fun e _ => pair_upper h (hn e) v)).trans ?_
  rw [←sum_div,sum_add_distrib]
  let a := fun i => expval (Radius.occ (q i)) v
  have hl : ∑ e : Fin r, a e.castSucc ≤ ∑ i, a i := by
    rw [Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (Radius.occ_nn _ _)
  have hr : ∑ e : Fin r, a e.succ ≤ ∑ i, a i := by
    rw [Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (Radius.occ_nn _ _)
  change ((∑ e : Fin r, a e.castSucc) + ∑ e : Fin r, a e.succ)/2 ≤ ∑ i, a i
  linarith only [hl,hr]

theorem bounds (q : Fin (r+1) ↪ Fin N) (h : y^2+z^2=1) (hv : ‖v‖ = 1) :
    -bonds q v y z ≤ 1 + 2*(r:ℝ)*(r+1)*energy q v ∧
    |bonds q v y z| ≤ 1 + 2*(r:ℝ)*(r+1)*energy q v + depleted q v := by
  have hl := lower q h hv
  refine ⟨hl,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [hl,depleted_nn q v]
  have hz : (-z)^2 + y^2 = 1 := by linarith only [h]
  linarith only [lower q hz hv,pair_total q h v]

end Path

end Squeezing.GraphEnergy.Clipped

module

public import Squeezing.RadiusCellSpin
public import Squeezing.RadiusExchange
public import Squeezing.GraphEnergyMeanBloch
public import Squeezing.GraphEnergyMatrix

@[expose] public section

/-!
# Observables on an open path

There are r bonds and r+1 distinct sites. A unit vector in the transverse
plane specifies the spin component used at both ends of each bond.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open scoped ComplexConjugate InnerProductSpace

namespace Path
variable {N r : ℕ} {v : Space N} {i j : Fin N} {y z : ℝ}


def field (y z : ℝ) (i : Fin N) : Op N :=
  (y:ℂ) • site Y i + (z:ℂ) • site Z i

def bonds (q : Fin (r+1) ↪ Fin N) (v : Space N) (y z : ℝ) :=
  ∑ e : Fin r, expval (field y z (q e.castSucc) * field y z (q e.succ)) v

def energy (q : Fin (r+1) ↪ Fin N) (v : Space N) :=
  ∑ e : Fin r, Radius.separation v (q e.castSucc) (q e.succ) ^ 2

def depleted (q : Fin (r+1) ↪ Fin N) (v : Space N) :=
  ∑ i, expval (Radius.occ (q i)) v

theorem energy_nn (q : Fin (r+1) ↪ Fin N) (v : Space N) : 0 ≤ energy q v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem depleted_nn (q : Fin (r+1) ↪ Fin N) (v : Space N) : 0 ≤ depleted q v :=
  sum_nonneg fun _ _ => Radius.occ_nn _ _

theorem field_y (i : Fin N) : field 1 0 i = site Y i := by
  rw [field,Complex.ofReal_one,Complex.ofReal_zero,one_smul,zero_smul ℂ (site Z i),add_zero]
theorem field_z (i : Fin N) : field 0 1 i = site Z i := by
  rw [field,Complex.ofReal_one,Complex.ofReal_zero,one_smul,zero_smul ℂ (site Y i),zero_add]

theorem field_star (y z : ℝ) (i : Fin N) : star (field y z i) = field y z i := by
  rw [field,star_add _ ((z:ℂ) • site Z i),star_smul _ (site Y i),star_smul _ (site Z i),
    Complex.star_def,Complex.conj_ofReal,Complex.conj_ofReal,
    y_axis.site_star,z_axis.site_star]

theorem field_square (h : y^2+z^2=1) (i : Fin N) :
    field y z i * field y z i = ((1/4:ℝ):ℂ) • (1:Op N) := by
  have hf : field y z i = (1/2:ℂ) • MeanField.atSite i 0 y z := by
    simp only [field,site,MeanField.atSite,Complex.ofReal_zero,
      smul_add,smul_smul]
    module
  rw [hf,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,MeanField.site_square,
    zero_pow (by decide : 2 ≠ 0),zero_add,h]
  norm_num [smul_smul]

theorem field_norm_sq (h : y^2+z^2=1) (i : Fin N) (v : Space N) :
    ‖field y z i v‖^2 = 1/4 * ‖v‖^2 := by
  rw [←square_form (field_star _ _ _),field_square h,expval_rsmul,eval_one]

theorem fields_commute (y z : ℝ) (i j : Fin N) : Commute (field y z i) (field y z j) := by
  by_cases h : i = j
  · rw [h]
  exact ((commute_scales (sites_commute Y Y h) _ _).add_right
    (commute_scales (sites_commute Y Z h) _ _)).add_left
    ((commute_scales (sites_commute Z Y h) _ _).add_right
    (commute_scales (sites_commute Z Z h) _ _))

theorem field_relabel (p : Equiv.Perm (Fin N)) (y z : ℝ) (i : Fin N) (v : Space N) :
    permute p (field y z i v) = field y z (p i) (permute p v) := by
  simp only [field,add_apply,smul_apply,map_add,map_smul,Radius.Cells.site_relabel]

end Path

end Squeezing.GraphEnergy.Clipped

module

public import Squeezing.DiffuseContrast

@[expose] public section

/-!
# The exact shear and the centered two-spin remainder
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
open Parity HybridProduct GraphCost
variable {K : Op N} {T : Mat N} {L : ℝ}

open GibbsSymmetry
open Complex (I)

def defect (T : Mat N) (a : ℝ) (i : Fin N) := ∑ j, T i j - a

def remainder (T : Mat N) (p : ℝ) := ∑ i, shifted X (p/2) i * row Z (T i)

theorem z_sum (N : ℕ) : jz N = ∑ i, site Z i := by
  rw [z_halfSpin,halfSpin,CollectiveTraces.sumLocal,Finset.smul_sum]
  rfl

theorem x_sum (N : ℕ) : jx N = ∑ i, site X i := by
  rw [x_halfSpin,halfSpin,CollectiveTraces.sumLocal,Finset.smul_sum]
  rfl

theorem collect (hb : T.IsSymm) (a : ℝ) :
    ∑ i, row Z (T i) = row Z (defect T a) + (a:ℂ) • jz N := by
  simp only [row,defect,z_sum,Finset.smul_sum,←Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have he : ∑ j, (T j i:ℂ) = ∑ j, (T i j:ℂ) :=
    Finset.sum_congr rfl fun j _ => congrArg Complex.ofReal (hb.apply i j)
  rw [←Finset.sum_smul,he,Complex.ofReal_sub,Complex.ofReal_sum]
  module

theorem row_parallel (hb : Bonds T L) (i : Fin N) :
    Commute (site X i) (row Z (T i)) := by
  have he : off T i = T i := by
    ext j
    by_cases hj : j = i <;> simp [off,hj,hb.hollow]
  rw [←he]
  exact HybridQuench.commute_scalar (row_commute _ _ _ _) _

theorem torque_site (i : Fin N) : torque (site Z i) (jy N) = site X i := by
  change I • ad (site Z i) (jy N) = _
  rw [skew,ad_eq,(site_relations i).yz,smul_neg,smul_smul,Complex.I_mul_I]
  module

theorem torque_direct (hk : Rotational K) (hb : Bonds T L) :
    torque (system K T) (jy N) = ∑ i, site X i * row Z (T i) := by
  have hf : torque (system K T) (jy N) = torque (deformation T) (jy N) := by
    change I • ((K+deformation T)*jy N-jy N*(K+deformation T)) =
      I • (deformation T*jy N-jy N*deformation T)
    rw [add_mul,mul_add,hk.y.eq,add_sub_add_left_eq_sub]
  rw [hf,deform_split hb.symm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [torque_site,(row_parallel hb i).eq]
  push_cast
  module

theorem shear_exact (hk : Rotational K) (hb : Bonds T L) (p a : ℝ) :
    torque (system K T) (jy N) - ((p*a/2:ℝ):ℂ) • jz N =
      remainder T p + ((p/2:ℝ):ℂ) • row Z (defect T a) := by
  rw [torque_direct hk hb,remainder]
  simp only [shifted,sub_mul,scalar_mul,one_mul,Finset.sum_sub_distrib,← Finset.smul_sum]
  rw [collect hb.symm a]
  push_cast
  module

theorem remainder_symmetric (hb : Bonds T L) (p : ℝ) :
    (remainder T p).toLinearMap.IsSymmetric := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  change star (remainder T p) = _
  rw [remainder,star_sum_op]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul (shifted X (p/2) i) (row Z (T i)),z_axis.row_star,shifted,
    star_sub (site X i) (((p/2:ℝ):ℂ) • (1:Op N)),x_axis.site_star,star_smul,star_one,
    Complex.star_def,Complex.conj_ofReal,mul_sub,sub_mul,(row_parallel hb i).eq,
    scalar_mul,mul_scalar,mul_one,one_mul]

theorem remainder_odd (T : Mat N) (p : ℝ) : OddSpin (remainder T p) := by
  intro v
  simp only [remainder,sum_apply,map_sum,mul_apply_eq_comp,even_x,
    show ∀ i, allX N (row Z (T i) v) = -(row Z (T i) (allX N v)) from
      fun i => odd_row _ v,map_neg,Finset.sum_neg_distrib]

end Squeezing.DiffuseSpin

module

public import Squeezing.GraphSpinQuenchLocal

@[expose] public section

/-!
# Collective torque and the product rule at second order
-/

noncomputable section
namespace Squeezing.GraphSpin.Quench
open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
  GraphDynamics Conjecture GibbsSymmetry
open scoped InnerProductSpace
open Finset
open Complex (I)
open Sharp (bilinear)
open WeightedTorque (spin_total)

variable {N : ℕ} {T U D : Mat N} {A B : Single} {i j k : Fin N}

theorem row_sum (A B : Single) (T : Mat N) :
    ∑ i, site A i * row B (T i) = bilinear A B T := by
  simp only [bilinear,row,mul_sum,mul_scalar]

theorem exchange (A B : Single) (hs : T.IsSymm) (hd : ∀ i, T i i = 0) :
    bilinear A B T = bilinear B A T := by
  rw [bilinear,bilinear,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases he : j=i
  · subst j
    rw [hd,Complex.ofReal_zero,zero_smul ℂ (site A i * site B i),
      zero_smul ℂ (site B i * site A i)]
  rw [(sites_commute A B he).eq,hs.apply i j]

theorem difference (A B : Single) (T U : Mat N) :
    bilinear A B (T-U) = bilinear A B T - bilinear A B U := by
  simp only [bilinear,Matrix.sub_apply,Complex.ofReal_sub,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by module

theorem collective_z (T U : Mat N) : flow T U (jz N) = 0 := by
  rw [flow_eq,ad_eq,(pair_charge T U).eq,sub_self,Sharp.op_scale_zero]

theorem second_z (T U : Mat N) : flow T U (flow T U (jz N)) = 0 := by
  rw [collective_z,map_zero]

theorem second_product (T U : Mat N) (F G : Op N) :
    flow T U (flow T U (F*G)) =
      flow T U (flow T U F)*G + (2:ℂ) • (flow T U F*flow T U G) +
      F*flow T U (flow T U G) := by
  rw [flow_mul,map_add,flow_mul,flow_mul]
  module

theorem flow_bilinear (T U D : Mat N) (A B : Single) :
    flow T U (bilinear A B D) =
      ∑ i, ∑ j, (D i j:ℂ) •
        (flow T U (site A i)*site B j + site A i*flow T U (site B j)) := by
  simp only [bilinear,map_sum,map_smul,flow_mul]

namespace Bonds
variable (h : Bonds T U)
include h

theorem collective_x :
    flow T U (jx N) = -bilinear Z Y (T-U) := by
  rw [x_halfSpin,spin_total,map_sum]
  simp only [h.local_x,sum_sub_distrib,row_sum,difference,
    exchange Y Z h.axial h.noZ,neg_sub]

theorem collective_y :
    flow T U (jy N) = bilinear Z X (T-U) := by
  rw [jy,y_halfSpin,spin_total,map_sum]
  simp only [h.local_y,sum_sub_distrib,row_sum,difference,exchange X Z h.axial h.noZ]

theorem second_x :
    flow T U (flow T U (jx N)) =
      -(∑ i, ∑ j, ((T-U) i j:ℂ) •
        ((site X i * row Y (T i) - site Y i * row X (T i))*site Y j +
          site Z i*(site Z j * row X (T j) - site X j * row Z (U j)))) := by
  simp only [h.collective_x,map_neg,flow_bilinear,h.local_y,h.local_z]

theorem second_y :
    flow T U (flow T U (jy N)) =
      ∑ i, ∑ j, ((T-U) i j:ℂ) •
        ((site X i * row Y (T i) - site Y i * row X (T i))*site X j +
          site Z i*(site Y j * row Z (U j) - site Z j * row Y (T j))) := by
  simp only [h.collective_y,flow_bilinear,h.local_x,h.local_z]

end Bonds

end Squeezing.GraphSpin.Quench

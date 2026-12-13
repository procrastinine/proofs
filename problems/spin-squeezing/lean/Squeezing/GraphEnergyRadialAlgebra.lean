module

public import Squeezing.GraphEnergyRadialFirst
public import Squeezing.WeightedTorqueAverage

@[expose] public section

/-!
# Local spin equations in the eigenvalue generator
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField HybridGibbs
open WeightedTorque
open Complex (I)
variable {P : Mat N} {u v c : ℝ} {A B : Single}
  {b : OrthonormalBasis ι ℂ (Space N)} {g q : ι → ℝ}

theorem on_site (A B : Single) (i : Fin N) :
    bracket A B i = ad (halfSpin N A) (site B i) := by
  rw [spin_total,ad_sum_left,Finset.sum_eq_single i]
  · rfl
  · exact fun j _ h => ad_disjoint A B h
  simp

theorem onsite_relations (i : Fin N) :
    GraphSpin.Vector (site X i) (site Y i) (site Z i) (site X i) (site Y i) (site Z i) := by
  have h := site_relations i
  rw [x_halfSpin,show jy N = halfSpin N Y from y_halfSpin N,z_halfSpin] at h
  constructor
  all_goals
    rw [←ad_eq,←bracket,on_site,ad_eq]
  exact h.xx
  exact h.xy
  exact h.xz
  exact h.yy
  exact h.yz
  exact h.yx
  exact h.zz
  exact h.zx
  exact h.zy

theorem site_field (hp : Regular P c) (A B : Single) (i : Fin N) :
    Commute (site A i) (row B (P i)) := by
  have he := row_commute A B P i
  rw [row_split,hp.hollow,Complex.ofReal_zero,zero_smul ℂ (site B i),sub_zero] at he
  exact (commute_scale he.symm (1/2:ℂ)).symm

def current (P : Mat N) (i : Fin N) : Op N :=
  site X i * row Y (P i) - site Y i * row X (P i)

theorem spin_x (hp : Regular P c) (u v : ℝ) (i : Fin N) :
    ad (coupling P u v) (site X i) =
      (2*I) • ((v:ℂ) • (site Y i * row Z (P i)) - (u:ℂ) • (site Z i * row Y (P i))) := by
  rw [generator,plane,ad_add_left,ad_scale_left,ad_add_left,ad_scale_left,
    local_ad hp,local_ad hp,local_ad hp]
  simp only [bracket,ad_eq,(onsite_relations i).xx,(onsite_relations i).yx,
    (onsite_relations i).zx,zero_mul,neg_mul (I • site Z i) (row Y (P i)),
    GibbsSymmetry.scalar_mul]
  module

theorem spin_y (hp : Regular P c) (u v : ℝ) (i : Fin N) :
    ad (coupling P u v) (site Y i) =
      (2*I) • ((u:ℂ) • (site Z i * row X (P i)) - (v:ℂ) • (site X i * row Z (P i))) := by
  rw [generator,plane,ad_add_left,ad_scale_left,ad_add_left,ad_scale_left,
    local_ad hp,local_ad hp,local_ad hp]
  simp only [bracket,ad_eq,(onsite_relations i).yy,(onsite_relations i).xy,
    (onsite_relations i).zy,zero_mul,neg_mul (I • site X i) (row Z (P i)),
    GibbsSymmetry.scalar_mul]
  module

theorem spin_z (hp : Regular P c) (u v : ℝ) (i : Fin N) :
    ad (coupling P u v) (site Z i) = (2*I*u) • current P i := by
  rw [generator,plane,ad_add_left,ad_scale_left,ad_add_left,ad_scale_left,
    local_ad hp,local_ad hp,site_axial hp,current]
  simp only [bracket,ad_eq,(onsite_relations i).xz,(onsite_relations i).yz,
    neg_mul (I • site Y i) (row X (P i)),GibbsSymmetry.scalar_mul]
  module

end Squeezing.GraphEnergy.Radial

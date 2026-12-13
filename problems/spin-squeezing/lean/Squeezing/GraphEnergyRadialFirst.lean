module

public import Squeezing.GraphEnergyRadialSpectrum
public import Squeezing.GraphEnergySharpSpin

@[expose] public section

/-!
# The exact first moment measures the planar exchange energy
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField HybridGibbs
open WeightedTorque (bracket ad_bilinear_site ad_add_left ad_scale_left)
variable {P : Mat N} {u v c : ℝ} {A B : Single}
  {b : OrthonormalBasis ι ℂ (Space N)} {g q : ι → ℝ}

def plane (P : Mat N) (u : ℝ) :=
  (u:ℂ) • (component X P + component Y P)

theorem generator (P : Mat N) (u v : ℝ) :
    coupling P u v = plane P u + (v:ℂ) • component Z P := by
  rw [coupling,V,plane,component_scale,component_scale,component_scale,smul_add]

theorem generator_sym (P : Mat N) (u v : ℝ) :
    (coupling P u v).toLinearMap.IsSymmetric := V_symmetric _ _ _

theorem local_ad (hp : Regular P c) (A B : Single) (l : Fin N) :
    ad (component A P) (site B l) =
      (2:ℂ) • (bracket A B l * row A (P l)) := by
  change ad (Sharp.bilinear A A P) (site B l) = _
  rw [ad_bilinear_site hp.symm,hp.hollow,Complex.ofReal_zero]
  module

theorem z_half (h : Anticommute A Z) (l : Fin N) :
    site Z l * bracket A Z l = -((1/2:ℂ) • site A l) := by
  rw [bracket,ad_eq,mul_sub,Sharp.site_anti h,←mul_assoc,mul_neg (site Z l) (site Z l * site A l),
    ←mul_assoc,z_axis.site_square,GibbsSymmetry.scalar_mul,one_mul]
  module

theorem site_plane (hp : Regular P c) (h : Anticommute A Z) (l : Fin N) :
    site Z l * ad (component A P) (site Z l) = -(site A l * row A (P l)) := by
  rw [local_ad hp,GibbsSymmetry.mul_scalar,←mul_assoc,z_half h,
    neg_mul ((1/2:ℂ) • site A l) (row A (P l)),GibbsSymmetry.scalar_mul]
  module

theorem site_axial (hp : Regular P c) (l : Fin N) :
    ad (component Z P) (site Z l) = 0 := by
  rw [local_ad hp,bracket,ad_eq,sub_self,zero_mul]
  module

theorem first_operator (hp : Regular P c) (u v : ℝ) :
    ∑ l, site Z l * ad (coupling P u v) (site Z l) = -plane P u := by
  simp only [generator,plane,ad_add_left,ad_scale_left,site_axial hp,Sharp.op_scale_zero,
    add_zero,GibbsSymmetry.mul_scalar,mul_add,site_plane hp (Sharp.reverse_anti zx_anti),
    site_plane hp yz_anti,←Finset.smul_sum,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    ←component_rows]
  module

theorem first_row (hp : Regular P c)
    (hg : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) (i : ι) :
    -(∑ j, transition b g i j * gap g i j) =
      law g (-1) i * expval (plane P u) (b i) := by
  have he := congrArg (fun A : Op N => expval A (b i)) (first_operator hp u v)
  change expval _ _ = expval _ _ at he
  rw [eval_sum,expval,neg_apply,inner_neg_right,Complex.neg_re] at he
  simp only [transition,mul_assoc,Finset.sum_mul,←Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [first_site (generator_sym P u v) hg,he,mul_neg,neg_neg]
  rfl

theorem first (hp : Regular P c)
    (hg : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) (f : ι → ℝ) :
    -(∑ i, ∑ j, transition b g i j * gap g i j * f i) =
      ∑ i, law g (-1) i * expval (plane P u) (b i) * f i := by
  simp only [←Finset.sum_mul,←Finset.sum_neg_distrib,←neg_mul,first_row hp hg]

theorem identity (hp : Regular P c)
    (hg : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) (f : ι → ℝ) :
    (∑ i, law g (-1) i * expval (plane P u) (b i) * f i) =
      (∑ i, ∑ j, transition b g i j * gap g i j * tilt g i j * f i) +
      1/2 * ∑ i, ∑ j, transition b g i j * gap g i j * (1+tilt g i j) * (f j - f i) :=
  (first hp hg f).symm.trans ((reversible b g).pair f)

theorem conserving (hq : ∀ i, jz N (b i) = (q i:ℂ) • b i)
    {i j : ι} (h : transition b g i j ≠ 0) : q j = q i :=
  charge_equal (GraphCost.axial_symmetric _) hq
    (fun l => sub_eq_zero.mp (site_relations l).zz) h

end Squeezing.GraphEnergy.Radial

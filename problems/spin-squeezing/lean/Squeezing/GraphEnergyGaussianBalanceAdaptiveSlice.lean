module

public import Squeezing.GraphEnergyGaussianBalanceMisfit

@[expose] public section

/-!
# Resolution identities at individual charge levels

Completeness of the extra measurement can be used at each charge
separately. The resulting majorants are independent of the choice
of measurement, even when choices at two charges are incompatible.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius

variable {N : ℕ} {w : Magnet N} {β a D : ℝ}
open Finset
variable {m : ℝ}
variable {X Y T : Op N}
variable {ι : Type} [Fintype ι] {f : w.Frame}


def levelVariance (f : w.Frame) (β m : ℝ) (i : ℕ) :=
  hs (radial w.A m * gibbsRoot w.H β * slice f (site N i)) ^ 2

theorem levelVariance_sum (hf : Lattice f) (β m : ℝ) :
    ∑ i ∈ range (N+1), levelVariance f β m i = thermal w.H (radial w.A m) β ^ 2 := by
  rw [thermal_root w.hH]
  exact slice_total hf _

namespace Resolution

variable (s : Resolution w ι)

theorem left_site (f : w.Frame) (q : ℝ) (T : Op N) :
    ∑ l, hs (s.op l*T*slice f q)^2 = hs (T*slice f q)^2 := by
  simp only [mul_assoc,s.left]

theorem right_site (f : w.Frame) (q : ℝ) (T : Op N) :
    ∑ l, hs (T*s.op l*slice f q)^2 = hs (T*slice f q)^2 := by
  have he (l : ι) : T*s.op l*slice f q = T*slice f q*s.op l := by
    rw [mul_assoc,(slice_commute f q (s.charge l)).symm.eq,←mul_assoc]
  simp only [he,s.right]

theorem move_site (f : w.Frame) (β a : ℝ) (i : ℕ) :
    ∑ l, s.move f β a l i ^2 ≤ hs (error w β a * slice f (site N i))^2 := by
  apply (sum_le_sum (s:=univ) fun l _ => s.move_square f β a l i).trans
  simp only [←sum_div,sum_add_distrib,s.left_site,s.right_site,add_self_div_two,le_refl]

theorem radial_site (f : w.Frame) (β m : ℝ) (i : ℕ) :
    ∑ l, intensity (radial w.A m) (s.block f β l (site N i))^2 =
      levelVariance f β m i := by
  let T := radial w.A m
  have ht (l : ι) : Commute T (s.op l) := by
    have ha : Commute (star w.A) (s.op l) :=
      Commute.star_left (by rw [s.self]; exact s.raise l)
    exact (ha.mul_left (s.raise l)).sub_left
      (HybridQuench.commute_scalar (Commute.one_left _) _)
  have h₁ (l : ι) (q : ℝ) : T*s.block f β l q =
      s.op l*(T*gibbsRoot w.H β)*slice f q := by
    rw [block,←mul_assoc,←mul_assoc,(ht l).eq,mul_assoc (s.op l)]
  have h₂ (l : ι) (q : ℝ) : T*star (s.block f β l q) =
      T*gibbsRoot w.H β*s.op l*slice f q := by rw [block_star,←mul_assoc,←mul_assoc]
  change ∑ l, intensity T (s.block f β l (site N i))^2 = _
  simp only [intensity_sq,h₂,h₁,←sum_div,sum_add_distrib,s.left_site,s.right_site,
    add_self_div_two]
  rfl

theorem misfit_site (f : w.Frame) (β : ℝ) (hm : 0 < m) (i : ℕ) :
    ∑ l, s.misfit f β m l i ^ 2 ≤ levelVariance f β m i / m^2 := by
  apply (sum_le_sum (s:=univ) fun l _ =>
    intensity_radial w.A (s.block f β l (site N i)) hm).trans
  simp only [←sum_div,s.radial_site,le_refl]

theorem skew_site (f : w.Frame) (β : ℝ) (hm : 0 < m)
    (hd : ‖star w.A*w.A-w.A*star w.A‖ ≤ D) (i : ℕ) :
    ∑ l, s.skew f β l i ^ 2 ≤
      2*D^2/m^2 * mass f β (site N i) + 4*D/m^4 * levelVariance f β m i := by
  apply (sum_le_sum (s:=univ) fun l _ =>
    intensity_skew w.A (s.block f β l (site N i)) hm hd).trans
  have hr := s.sum_charge f β i
  simp only [s.law_eq,root] at hr
  simp only [sum_add_distrib,←mul_sum,s.radial_site,hr,le_refl]

end Resolution


end Squeezing.GraphEnergy.Gaussian.Balance

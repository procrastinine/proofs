module

public import Squeezing.SharpPressureBasis
public import Squeezing.LayerPressure
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section

/-!
# Product fields aligned with the local mean spins

The field is chosen so that the local mean of the reference product
is z times the measured mean. Taking z below one allows pure as well
as mixed local states, with a bound uniform as z tends to one.
-/

noncomputable section
namespace Squeezing.SharpPressure

open ChainOperators GuardHilbert GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField
open HybridCasimir HybridGibbs Mixed MixedNoise OAT ThermalQuench Exchange
open GibbsSymmetry QuarticThermal.Distance Velocity.Pointer
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {σ : Op N} {x r z : ℝ}

def field (z r : ℝ) := Real.artanh (z*r)/r

theorem field_pos (hz : 0 ≤ z) (hr : 0 ≤ r) : 0 ≤ field z r :=
  div_nonneg (Real.artanh_nonneg (mul_nonneg hz hr)) hr

theorem field_eq (hz : z ∈ Set.Ico (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Real.tanh (field z r*r) = z*r := by
  rcases hr.1.eq_or_lt with h|h
  · subst r
    simp
  rw [field,div_mul_cancel₀ _ h.ne',Real.tanh_artanh]
  exact ⟨(by norm_num : (-1:ℝ) < 0).trans_le (mul_nonneg hz.1 hr.1),
    (mul_le_of_le_one_right hz.1 hr.2).trans_lt hz.2⟩

theorem tangent (x y : ℝ) :
    Real.log (2*Real.cosh x) + (y-x)*Real.tanh x ≤ Real.log (2*Real.cosh y) := by
  let f := fun u => Real.log (2*Real.cosh u) - u * Real.tanh x
  have hd (u : ℝ) : HasDerivAt f (Real.tanh u - Real.tanh x) u := by
    have hp := Real.cosh_pos u
    have hh := (((Real.hasDerivAt_cosh u).const_mul 2).log
      (by change 2*Real.cosh u ≠ 0; positivity)).sub ((hasDerivAt_id' u).mul_const (Real.tanh x))
    rw [one_mul,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),←Real.tanh_eq_sinh_div_cosh] at hh
    exact hh
  have hh : f x ≤ f y := by
    rcases le_total x y with h|h
    · have hm : MonotoneOn f (Set.Ici x) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
          (fun u _ => (hd u).continuousAt.continuousWithinAt)
          (fun u _ => (hd u).hasDerivWithinAt)
          (fun _ hu => sub_nonneg.mpr (Layer.Thermal.tanh_increasing.monotone
            (Set.mem_Ici.mp (interior_subset hu))))
      exact hm le_rfl h h
    have hm : AntitoneOn f (Set.Iic x) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _)
        (fun u _ => (hd u).continuousAt.continuousWithinAt)
        (fun u _ => (hd u).hasDerivWithinAt)
        (fun _ hu => sub_nonpos.mpr (Layer.Thermal.tanh_increasing.monotone
          (Set.mem_Iic.mp (interior_subset hu))))
    exact hm h le_rfl h
  unfold f at hh
  linarith only [hh]

theorem field_loss (hz : z ∈ Set.Ico (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1) (a : ℝ) :
    sitePressure (field z r) r - field z r*r^2 ≤ sitePressure a r - a*r^2 + (1-z)*|a| := by
  have ht := tangent (field z r*r) (a*r)
  rw [field_eq hz hr] at ht
  have hu : 0 ≤ 1-z := sub_nonneg.mpr hz.2.le
  have hv : a*r^2 ≤ |a| := (mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg r)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr.1 hr.2))
  unfold sitePressure
  linear_combination ht + (1-z)*hv + (1-z)*r^2*field_pos hz.1 hr.1

def fields (σ : Op N) (z : ℝ) := ∑ i, (field z (radius σ i):ℂ) • aligned σ i
def pressure (σ : Op N) (z : ℝ) :=
  ∑ i, sitePressure (field z (radius σ i)) (radius σ i)

theorem fields_symmetric (σ : Op N) (z : ℝ) :
    (fields σ z).toLinearMap.IsSymmetric :=
  sum_symm fun i => scalar_symmetric
    (show (aligned σ i).toLinearMap.IsSymmetric from site_symm _ _ _ _) _

theorem pressure_loss (d : Density σ) (hz : z ∈ Set.Ico (0:ℝ) 1) (a : ℝ) :
    pressure σ z - mean σ (fields σ z) ≤
      (∑ i, sitePressure a (radius σ i)) - a*intensity σ + N*((1-z)*|a|) := by
  have hi := sum_le_sum (s:=univ) fun i _ => field_loss hz (radius_bounds d i) a
  simpa only [pressure,fields,mean_sum,mean_scale,aligned_mean,←radius_sq,intensity,
    sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←Finset.mul_sum] using hi

end Squeezing.SharpPressure

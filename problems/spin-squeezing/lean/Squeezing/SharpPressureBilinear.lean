module

public import Squeezing.SharpPressureMixed
public import Squeezing.GraphEnergySharpClassical

@[expose] public section

/-!
# Three like-axis interactions and one mixed interaction

The same spectral threshold works for all four terms. A fourth of
the entropy deficit is spent on each, leaving a classical pressure
and an additive error controlled by the matrices alone.
-/

noncomputable section
namespace Squeezing.SharpPressure

open ChainOperators GuardHilbert GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField
open HybridCasimir HybridGibbs Mixed MixedNoise SpinTraces OAT ThermalQuench Exchange
open ProductEnergy.TwoPoint (cut cut_entry fair fair_total fair_nonneg)
open GibbsSymmetry Velocity.Pointer
open Finset hiding diag

variable {N : ℕ} {σ : Op N} {A B : Single} {D : ℝ} {T x y z w : Mat N}

theorem restore (d : Density σ) (ha : Axis A) (hb : Axis B) (T : Mat N) :
    mean σ (Sharp.bilinear A B T) - Sharp.coupling T (mag σ A) (mag σ B)/4 ≤
      (∑ i, ∑ j, ProductEnergy.TwoPoint.off T i j * difference σ A B i j) + diag T := by
  simp only [Sharp.bilinear,Sharp.coupling,mean_sum,mean_scale,Finset.sum_div,
    ←sum_sub_distrib,diag,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hh (j) : T i j * mean σ (site A i * site B j) - T i j * (mag σ A i*mag σ B j)/4 =
      ProductEnergy.TwoPoint.off T i j * difference σ A B i j +
        (if i=j then T i i * difference σ A B i i else 0) := by
    by_cases hij : i=j
    · subst j
      simp [ProductEnergy.TwoPoint.off,difference]
      ring
    simp [ProductEnergy.TwoPoint.off,difference,hij]
    ring
  simp_rw [hh]
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _)]
  apply add_le_add_right
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_of_le_one_right (abs_nonneg _) (difference_abs d ha hb i i)))

theorem bilinear_general (d : Density σ) (ha : Axis A) (hb : Axis B) (hD : 0 < D)
    (T : Mat N) (hs : T.IsSymm)
    (hl : ((1/(32*D):ℝ) • (1:Mat N) + T).PosSemidef)
    (hu : ((1/(32*D):ℝ) • (1:Mat N) - T).PosSemidef) (a : ℝ) :
    mean σ (Sharp.bilinear A B T) ≤ Sharp.coupling T (mag σ A) (mag σ B)/4 +
      shortfall d a/D + diag T + 32*D*frob T := by
  linarith only [restore d ha hb T,off_bound d ha hb hD hs hl hu a]

structure Small (T : Mat N) : Prop where
  symmetric : T.IsSymm
  lower : ((1/128:ℝ) • (1:Mat N) + T).PosSemidef
  upper : ((1/128:ℝ) • (1:Mat N) - T).PosSemidef

namespace Small

theorem component (h : Small T) (d : Density σ) (ha : Axis A) (a : ℝ) :
    mean σ (GraphEnergy.component A T) ≤ quad T (mag σ A)/4 +
      shortfall d a/4 + diag T + 64*frob T := by
  have hh := (Matrix.PosSemidef.one (n:=Fin N) (R:=ℝ)).smul
    (by norm_num : 0 ≤ (1/128:ℝ))
  have hl := hh.add h.lower
  have hu := hh.add h.upper
  rw [←add_assoc,←add_smul,show (1/128:ℝ)+1/128 = 1/(16*4) by norm_num] at hl
  rw [←add_sub_assoc,←add_smul,show (1/128:ℝ)+1/128 = 1/(16*4) by norm_num] at hu
  have hv := component_general d (A:=fun _ => A) (fun _ => ha)
    (by norm_num : (0:ℝ)<4) T h.symmetric hl hu a
  rw [show (16:ℝ)*4=64 by norm_num] at hv
  exact hv

theorem bilinear (h : Small T) (d : Density σ) (ha : Axis A) (hb : Axis B) (a : ℝ) :
    mean σ (Sharp.bilinear A B T) ≤ Sharp.coupling T (mag σ A) (mag σ B)/4 +
      shortfall d a/4 + diag T + 128*frob T := by
  have hl := h.lower
  have hu := h.upper
  rw [show (128:ℝ)=32*4 by norm_num] at hl hu
  have hv := bilinear_general d ha hb (by norm_num : (0:ℝ)<4) T h.symmetric hl hu a
  rw [show (32:ℝ)*4=128 by norm_num] at hv
  exact hv

end Small

theorem small_four (d : Density σ) (ha : Axis A) (hb : Axis B)
    (hx : Small x) (hy : Small y) (hz : Small z) (hw : Small w) (a : ℝ) :
    d.entropy + mean σ (V x y z + Sharp.bilinear A B w) ≤
      (∑ i, sitePressure a (radius σ i)) - a*intensity σ +
      (classicalValue σ x y z + Sharp.coupling w (mag σ A) (mag σ B)/4) +
      (diag x + diag y + diag z + diag w) + 64*(frob x + frob y + frob z) + 128*frob w := by
  have h₁ := hx.component d x_axis a
  have h₂ := hy.component d y_axis a
  have h₃ := hz.component d z_axis a
  have h₄ := hw.bilinear d ha hb a
  unfold shortfall at h₁ h₂ h₃ h₄
  rw [mean_add,V,mean_add,mean_add,classicalValue]
  linarith only [h₁,h₂,h₃,h₄]

end Squeezing.SharpPressure

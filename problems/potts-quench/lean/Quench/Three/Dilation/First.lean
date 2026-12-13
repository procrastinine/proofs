module

public import Quench.Three.Dilation.Annuli

/-!
# Constancy of an annular vacuum amplitude

In each family the bottom label minimizes the rate strictly. Its
coefficient can therefore be read off on the positive temperature
axis. For charged and vacuum families, a pointwise comparison of
these coefficients suffices for exact constancy in circumference.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Complex Filter Topology FourPhase Quench.Potts.Three.Modular
open scoped Real

def bottom (i : Index) : Label := ⟨i,0,0⟩

theorem bottom_rate (i : Index) : (bottom i).rate = 4*π*rho i := by
  rw [Label.energy]
  simp only [bottom,Label.chiralL,Label.chiralR,Nat.cast_zero]
  ring

theorem bottom_less {i : Index} {A : Label → ℂ} (a : Label)
    (h : a ≠ bottom i) (ha : restrictTo i A a ≠ 0) : (bottom i).rate < a.rate := by
  obtain ⟨j,m,k⟩ := a
  have he : j = i := of_not_not fun hn => ha (by simp [restrictTo,hn])
  subst j
  simp only [bottom,ne_eq,Label.mk.injEq,true_and,not_and] at h
  have hp : 0 < (m:ℝ)+k := by exact_mod_cast (show 0 < m+k by omega)
  rw [bottom_rate,Label.energy]
  simp only [Label.chiralL,Label.chiralR]
  linarith [mul_pos Real.pi_pos hp]

theorem first_axis {A : Label → ℂ} {M : ℝ → ℝ} (h : Small A M) (i : Index) :
    Tendsto (fun y : ℝ => prefactor i y * traceOf (restrictTo i A) y y) atTop
      (𝓝 (A (bottom i))) := by
  have hs : Summable (fun a => ‖Real.exp (-a.rate) • restrictTo i A a‖) := by
    refine ((h.restrict i).summable (z := ((1:ℝ):ℂ)) (w := ((1:ℝ):ℂ)) one_pos one_pos).norm.congr
      fun a => ?_
    rw [modeAt_real,neg_one_mul,real_smul,mul_comm]
  have hh := first_term (bottom i) bottom_less hs
  rw [show restrictTo i A (bottom i) = A (bottom i) from ite_eq_left rfl] at hh
  refine hh.congr fun y => ?_
  rw [real_smul,bottom_rate,mul_comm y,traceOf,prefactor]
  congr 1
  refine tsum_congr fun a => ?_
  rw [modeAt_real,real_smul,mul_comm]

theorem prefactor_bound {A : Label → ℂ} {M : ℝ → ℝ} (h : Small A M)
    (i : Index) {y : ℝ} (hy : 1 ≤ y) :
    ‖prefactor i y * traceOf (restrictTo i A) y y‖ ≤
      M (1/2) * ((∑' a : Label, Real.exp (-(1/2:ℝ)*a.rate)) *
        Real.exp (2*π/15) * Real.exp (bottom i).rate) := by
  have hx : (0:ℝ) < 1/2 := by norm_num
  have hp : 0 < (y:ℂ).re := one_pos.trans_le hy
  have hu : ((1:ℝ):ℂ).re ∈ Set.Icc (2*(1/2:ℝ)) 1 := by norm_num
  have hs := ((h.restrict i).summable hp hp).mul_left (prefactor i y)
  rw [traceOf,← tsum_mul_left,← tsum_mul_right,← tsum_mul_right,← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum ?_
    ((((label_summable hx).mul_right (Real.exp (2*π/15))).mul_right
      (Real.exp (bottom i).rate)).mul_left _))
  intro a
  refine le_trans (b := ‖restrictTo i A a * modeAt a 1 1‖ * Real.exp (bottom i).rate) ?_ ?_
  · rw [norm_mul,prefactor,← bottom_rate,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_mul,norm_mul,modeAt_real,← ofReal_one,modeAt_real,norm_real,norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_left_comm,← Real.exp_add,mul_assoc,← Real.exp_add]
    by_cases ha : restrictTo i A a = 0
    · simp [ha]
    have hm : (bottom i).rate ≤ a.rate := by
      by_cases he : a = bottom i
      · subst a;exact le_rfl
      exact (bottom_less a he ha).le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hm)])) (norm_nonneg _)
  have hh := (h.restrict i).bound a hx hu hu
  rw [ofReal_one,mul_one] at hh
  rw [← mul_assoc _ _ (Real.exp _)]
  exact mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le

theorem Annuli.leading (H : Annuli) (i : Index) :
    Leading H.kernel i (fun r => H.A r (bottom i)) := by
  refine ⟨⟨H.continuous _,?_⟩,?_,fun t => first_axis (H.small t) i⟩
  · let C := H.C 1 * Real.exp (1*(bottom i).rate)
    refine ⟨max C 1,lt_max_of_lt_right one_pos,fun t => ?_⟩
    refine (H.small t _ one_pos (bottom i)).trans ?_
    rw [mul_assoc,mul_comm (weight _)]
    exact mul_le_mul_of_nonneg_right (le_max_left C 1) (weight_pos _).le
  let D := H.C (1/2) * ((∑' a : Label, Real.exp (-(1/2:ℝ)*a.rate)) *
    Real.exp (2*π/15) * Real.exp (bottom i).rate)
  refine ⟨max D 1,lt_max_of_lt_right one_pos,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  intro t
  refine (prefactor_bound (H.small t) i hy).trans ?_
  rw [mul_assoc,mul_comm (weight _)]
  exact mul_le_mul_of_nonneg_right (le_max_left D 1) (weight_pos _).le

theorem Annuli.constant (H : Annuli)
    (h : ∀ t, H.A t (bottom 0) = ↑(H.A t (bottom 0)).re ∧
      H.A t (bottom 2) = ↑(H.A t (bottom 2)).re ∧ 0 ≤ (H.A t (bottom 0)).re ∧
      (H.A t (bottom 0)).re ≤ (H.A t (bottom 2)).re) (t : ℝ) :
    H.A t (bottom 0) = H.A 0 (bottom 0) :=
  Kernel.vacuum_constant (H.leading 0) (H.leading 2) h t

end Quench.Potts.Three.Magnetic.Dilation

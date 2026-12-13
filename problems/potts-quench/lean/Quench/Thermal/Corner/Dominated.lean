module

public import Quench.Thermal.Corner.Rectangle
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# The limit as the left edge approaches the imaginary axis
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal.Corner

open Complex Metric MeasureTheory
open scoped Real
open Potts.HarmonicBox

variable {δ ε s p u R c y : ℝ} {z : ℂ} {K : ℂ → ℂ} {H : ℝ → ℝ}

theorem Data.nonneg (h : Data K H) (hy : 0 < y) : 0 ≤ H y := by
  simpa using (norm_nonneg _).trans (h.upper ((y:ℂ)*I) (by simpa using hy))

theorem Data.edge_norm (h : Data K H) (hs : s ≤ 5) (hp : p ≤ s) (he : 0 < ε)
    (hd : 0 ≤ δ) (hy : 0 < y) (hR : H y * y^u ≤ R) :
    ‖edge K δ ε s p y‖ ≤ R * ε^(p-s) * y^(s-u-1) := by
  let w := (δ:ℂ)+y*I
  have hi : w.im = y := by simp [w]
  have hu : ‖K w‖ ≤ H y := hi ▸ h.upper w (hi.symm ▸ hy)
  have hx : y ≤ ‖w‖ := le_trans ((le_abs_self y).trans_eq (congrArg abs hi.symm)) (abs_im_le_norm w)
  have hv : ε ≤ ‖w+ε‖ := by
    refine le_trans ?_ (le_trans (le_abs_self _) (abs_re_le_norm _))
    simp [w,hd]
  have ht : ‖w-δ‖ = y := by simp [w,abs_of_pos hy]
  rw [edge,test,kernel,norm_mul,norm_I,one_mul,norm_mul,norm_mul,norm_mul,norm_pow,
    norm_cpow_real,norm_cpow_real,ht]
  calc
    _ ≤ y^4 * y^(s-5) * ε^(p-s) * (R / y^u) := by
      refine mul_le_mul ?_ (hu.trans ((le_div_iff₀ (by positivity)).mpr hR)) (norm_nonneg _)
        (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hy hx (sub_nonpos.mpr hs)) (by positivity))
        (Real.rpow_le_rpow_of_nonpos he hv (sub_nonpos.mpr hp)) (by positivity) (by positivity)
    _ = _ := by
      rw [show s-u-1 = 4+(s-5)-u by ring,Real.rpow_sub hy (4+(s-5)) u,Real.rpow_add hy,Real.rpow_ofNat]
      ring

theorem Data.measurable (h : Data K H) (s p : ℝ) (he : 0 < ε) (δ : ℝ) :
    AEStronglyMeasurable (edge K δ ε s p) (volume.restrict (Set.Ioc 0 1)) := by
  refine ContinuousOn.aestronglyMeasurable (fun y hy => ?_) measurableSet_Ioc
  have hi : 0 < ((δ:ℂ)+y*I).im := by simpa using hy.1
  have hd := ((kernel_diff s p δ he (Or.inr hi.ne')).mul
    (h.hol _ (.inl hi))).continuousAt
  exact (continuousAt_const.mul (hd.comp (f := fun y : ℝ => (δ:ℂ)+y*I)
    (by fun_prop))).continuousWithinAt

theorem Data.dominated (h : Data K H) (hH : Bound H u) (hus : u < s) (hs : s ≤ 5)
    (hp : p ≤ s) (he : 0 < ε) :
    IntegrableOn (edge K 0 ε s p) (Set.Ioc 0 1) ∧
      Tendsto (fun δ : ℝ => ∫ y in Set.Ioc (0:ℝ) 1, edge K δ ε s p y) (𝓝[>] 0)
        (𝓝 (∫ y in Set.Ioc (0:ℝ) 1, edge K 0 ε s p y)) := by
  obtain ⟨R,_,hR⟩ := hH
  let B (y : ℝ) := R * ε^(p-s) * y^(s-u-1)
  have hb : IntegrableOn B (Set.Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s-u-1))).const_mul _
  have hu (δ : ℝ) (hd : 0 ≤ δ) :
      ∀ᵐ y ∂volume.restrict (Set.Ioc 0 1), ‖edge K δ ε s p y‖ ≤ B y :=
    (ae_restrict_mem measurableSet_Ioc).mono fun y hy =>
      h.edge_norm hs hp he hd hy.1 (hR y hy.1 hy.2)
  refine ⟨hb.mono' (h.measurable s p he 0) (hu 0 le_rfl),?_⟩
  exact tendsto_integral_filter_of_dominated_convergence B
    (.of_forall (h.measurable s p he))
    (eventually_mem_nhdsWithin.mono fun _ hd => hu _ (le_of_lt hd)) hb
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hy =>
      (edge_limit h s p he hy.1).mono_left nhdsWithin_le_nhds)

theorem Data.uniform_edge (h : Data K H) (hH : Bound H u) (hus : u < s) (hs : s ≤ 5)
    (hp : p ≤ s) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε →
      (∫ y in Set.Ioc (0:ℝ) 1, (edge K 0 ε s p y).re) ≤ M := by
  obtain ⟨M,hM,hm⟩ := h.rectangle hs hp
  refine ⟨M,hM,?_⟩
  intro ε he
  obtain ⟨hi,ht⟩ := h.dominated hH hus hs hp he
  have hr : (∫ y in Set.Ioc (0:ℝ) 1, (edge K 0 ε s p y).re) =
      (∫ y in Set.Ioc (0:ℝ) 1, edge K 0 ε s p y).re := integral_re hi
  rw [hr]
  refine le_of_tendsto (continuous_re.continuousAt.tendsto.comp ht) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)]
    with δ hd hd'
  exact hm ε he δ ⟨hd,hd'⟩

end Quench.Thermal.Corner
end

module

public import Kpz.Profile.WavePainleveTiltCompact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differentiating the truncated spatial primitive
-/

@[expose] public section

noncomputable section

open Set Filter Real MeasureTheory
open scoped Topology Interval

namespace Kpz.Profile.Painleve.Tilt

variable (T : Tilt) {y s u : ℝ}

namespace Joint

variable {f g : ℝ → ℝ → ℝ} (hf : Joint u f)

include hf

lemma integrable (hu : 0 ≤ u) (hy : y ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (f y) volume (-u) u := by
  apply ContinuousOn.intervalIntegrable_of_Icc (neg_le_self hu)
  unfold Joint at hf
  exact hf.comp (f:=fun s => (s,y)) (by fun_prop) (fun _ hs => ⟨hs,hy⟩)

lemma continuous_integral (hu : 0 ≤ u) :
    ContinuousOn (fun y => ∫ s in -u..u, f y s) (Icc (0:ℝ) 1) := by
  simp only [intervalIntegral.integral_of_le (neg_le_self hu)]
  obtain ⟨C,hC⟩ := (compact u).exists_bound_of_continuousOn hf
  refine continuousOn_of_dominated (fun y hy => (hf.integrable hu hy).aestronglyMeasurable)
    (bound:=fun _ => C) ?_ (integrableOn_const measure_Ioc_lt_top.ne) ?_
  · intro y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hC (s,y) ⟨Ioc_subset_Icc_self hs,hy⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    unfold Joint at hf
    exact hf.comp (f:=fun y => (s,y)) (by fun_prop) (fun _ hy => ⟨Ioc_subset_Icc_self hs,hy⟩)

lemma derivative (hg : Joint u g) (hu : 0 ≤ u) (hy : y ∈ Ioo (0:ℝ) 1)
    (hd : ∀ {y}, 0 < y → ∀ s, HasDerivAt (fun z => f z s) (g y s) y) :
    HasDerivAt (fun z => ∫ s in -u..u, f z s) (∫ s in -u..u, g y s) y := by
  obtain ⟨C,hC⟩ := (compact u).exists_bound_of_continuousOn hg
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds hy.1 hy.2) (bound:=fun _ => C) ?_
    (hf.integrable hu (Ioo_subset_Icc_self hy)) ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    rw [uIoc_of_le (neg_le_self hu)]
    exact (hf.integrable hu (Ioo_subset_Icc_self hz)).aestronglyMeasurable
  · rw [uIoc_of_le (neg_le_self hu)]
    exact (hg.integrable hu (Ioo_subset_Icc_self hy)).aestronglyMeasurable
  · rw [uIoc_of_le (neg_le_self hu)]
    exact Eventually.of_forall fun s hs z hz =>
      hC (s,z) ⟨Ioc_subset_Icc_self hs,Ioo_subset_Icc_self hz⟩
  · exact Eventually.of_forall fun s _ _ hz => hd hz.1 s

end Joint

def A (u y : ℝ) := (∫ s in -u..u, T.G y s) - (u-y^2)^2/2

def B (u y : ℝ) := (∫ s in -u..u, T.J y s) + 2*y*(u-y^2)

def C (u y : ℝ) := (∫ s in -u..u, T.K y s) + 2*u - 6*y^2

lemma A_continuous (hu : 0 ≤ u) : ContinuousOn (T.A u) (Icc (0:ℝ) 1) :=
  ((T.jointG u).continuous_integral hu).sub (by fun_prop)

lemma dA (hu : 0 ≤ u) (hy : y ∈ Ioo (0:ℝ) 1) : HasDerivAt (T.A u) (T.B u y) y := by
  have h := (T.jointG u).derivative (T.jointJ u) hu hy T.dG
  convert h.sub (((((hasDerivAt_id' y).pow 2).const_sub u).pow 2).div_const 2) using 1
  · rfl
  simp [B]
  ring

lemma dB (hu : 0 ≤ u) (hy : y ∈ Ioo (0:ℝ) 1) : HasDerivAt (T.B u) (T.C u y) y := by
  have h := (T.jointJ u).derivative (T.jointK u) hu hy T.dJ
  convert h.add (((hasDerivAt_id' y).const_mul 2).mul
    (((hasDerivAt_id' y).pow 2).const_sub u)) using 1
  · rfl
  simp [C]
  ring

end Kpz.Profile.Painleve.Tilt

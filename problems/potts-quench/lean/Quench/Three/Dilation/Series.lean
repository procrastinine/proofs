module

public import Quench.Three.Dilation.Modes

/-!
# Continuity of the varying thermal series

Exponential control with arbitrarily small exponent is uniform on
both sides of the marked trace. This yields convergence when the
labels, the two temperatures and the circumference vary together.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Complex Filter Topology FourPhase Quench.Potts.Three.Modular
open scoped Real

variable {z w : ℂ} {A : Label → ℂ} {M : ℝ → ℝ}

theorem compact_temps (hz : 0 < z.re) (hw : 0 < w.re) :
    ∃ x b : ℝ, 0 < x ∧ ∀ᶠ p : ℂ × ℂ in 𝓝 (z,w),
      p.1.re ∈ Set.Icc (2*x) b ∧ p.2.re ∈ Set.Icc (2*x) b := by
  let x := min z.re w.re / 4
  let b := max z.re w.re + 1
  have hx : 0 < x := by unfold x; positivity
  have ht : 2*x < min z.re w.re := by unfold x; linarith [lt_min hz hw]
  have hl : z.re ∈ Set.Ioo (2*x) b :=
    ⟨ht.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt (lt_add_one _)⟩
  have hr : w.re ∈ Set.Ioo (2*x) b :=
    ⟨ht.trans_le (min_le_right _ _),(le_max_right _ _).trans_lt (lt_add_one _)⟩
  refine ⟨x,b,hx,?_⟩
  filter_upwards [((continuous_re.comp continuous_fst).tendsto (z,w)).eventually
      (isOpen_Ioo.mem_nhds hl),((continuous_re.comp continuous_snd).tendsto (z,w)).eventually
      (isOpen_Ioo.mem_nhds hr)] with p hp hq
  exact ⟨Set.Ioo_subset_Icc_self hp,Set.Ioo_subset_Icc_self hq⟩

theorem Small.analytic (h : Small A M) : Along (traceOf A) := by
  intro Z W u hZ hW hz hw
  obtain ⟨x,b,hx,he⟩ := compact_temps hz hw
  have hh := (hZ.continuousAt.prodMk_nhds hW.continuousAt).eventually he
  obtain ⟨ε,hε,hU⟩ := Metric.mem_nhds_iff.mp
    (hh.and (hZ.eventually_analyticAt.and hW.eventually_analyticAt))
  have hs := ((label_summable hx).mul_right (Real.exp (2*π*b/15))).mul_left (M x)
  refine (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun a v => A a * modeAt a (Z v) (W v)) (U := Metric.ball u ε) hs ?_
    Metric.isOpen_ball ?_).analyticAt (Metric.ball_mem_nhds _ hε)
  · intro a v hv
    have h₁ := (hU hv).2.1.differentiableAt
    have h₂ := (hU hv).2.2.differentiableAt
    exact DifferentiableAt.differentiableWithinAt (by unfold modeAt Modular.turn; fun_prop)
  exact fun a v hv => h.bound a hx (hU hv).1.1 (hU hv).1.2

theorem trace_tendsto {ι : Type*} {l : Filter ι} {B : ι → Label → ℂ} {Z W : ι → ℂ}
    (hb : ∀ᶠ i in l, Small (B i) M)
    (ha : ∀ a, Tendsto (fun i => B i a) l (𝓝 (A a)))
    (hZ : Tendsto Z l (𝓝 z)) (hW : Tendsto W l (𝓝 w))
    (hz : 0 < z.re) (hw : 0 < w.re) :
    Tendsto (fun i => traceOf (B i) (Z i) (W i)) l (𝓝 (traceOf A z w)) := by
  obtain ⟨x,b,hx,he⟩ := compact_temps hz hw
  have hs := ((label_summable hx).mul_right (Real.exp (2*π*b/15))).mul_left (M x)
  refine tendsto_tsum_of_dominated_convergence hs ?_ ?_
  · intro a
    exact (ha a).mul (((show Continuous (fun p : ℂ × ℂ => modeAt a p.1 p.2)
      by unfold modeAt Modular.turn; fun_prop).tendsto (z,w)).comp (hZ.prodMk_nhds hW))
  filter_upwards [hb,(hZ.prodMk_nhds hW).eventually he] with i hi h
  exact fun a => hi.bound a hx h.1 h.2

theorem trace_group (h : Small A M) (hz : 0 < z.re) (hw : 0 < w.re) :
    traceOf A z w = ∑ i, traceOf (restrictTo i A) z w := by
  unfold traceOf
  rw [← Summable.tsum_finsetSum (f := fun i a => restrictTo i A a * modeAt a z w)
    (fun i _ => (h.restrict i).summable hz hw)]
  simp [restrictTo,ite_mul]

theorem trace_along (i : Index) (A : Label → ℂ) (z w : ℂ) :
    traceOf (restrictTo i A) (z-I) w = phases.z i * traceOf (restrictTo i A) z w := by
  rw [traceOf,traceOf,← tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [(modeAt_shift a z w).1]
  by_cases h : a.family = i
  · rw [h,mul_left_comm]
  simp [restrictTo,h]

theorem trace_period (A : Label → ℂ) (z w : ℂ) :
    traceOf A (z-I) (w+I) = traceOf A z w := by
  refine tsum_congr fun a => ?_
  rw [(modeAt_shift a z (w+I)).1,← (modeAt_shift a z (w+I)).2,add_sub_cancel_right]

end Quench.Potts.Three.Magnetic.Dilation

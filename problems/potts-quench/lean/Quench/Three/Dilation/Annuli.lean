module

public import Quench.Three.Dilation.Coefficients

/-!
# The exchange kernel from annular spectra

Every family of annular coefficients satisfying radial inversion and
an exponential envelope gives a kernel on two temperatures. A
component with fixed translation phase is obtained by restricting
the coefficients to the corresponding family.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Complex Filter Topology FourPhase Quench.Potts.Three.Modular
open scoped Real ComplexConjugate

variable {z w : ℂ} {A : Label → ℂ} {M : ℝ → ℝ}

theorem Small.sum_bound (h : Small A M) {x b : ℝ} (hx : 0 < x)
    (hz : z.re ∈ Set.Icc (2*x) b) (hw : w.re ∈ Set.Icc (2*x) b) :
    ‖traceOf A z w‖ ≤ M x * ((∑' a : Label, Real.exp (-x*a.rate)) * Real.exp (2*π*b/15)) := by
  have ha := h.summable ((by positivity : 0 < 2*x).trans_le hz.1)
    ((by positivity : 0 < 2*x).trans_le hw.1)
  rw [traceOf,← tsum_mul_right,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm ha.norm).trans (ha.norm.tsum_le_tsum
    (fun a => h.bound a hx hz hw)
    (((label_summable hx).mul_right (Real.exp (2*π*b/15))).mul_left _))

namespace Annuli

variable (H : Annuli)

theorem continuous_part (i : Index) : Continuous (fun t => restrictTo i (H.A t)) := by
  rw [continuous_pi_iff]
  intro a
  by_cases h : a.family = i
  · simpa only [restrictTo,h,ite_true] using H.continuous a
  simp only [restrictTo,h,ite_false]
  exact continuous_const

theorem full_continuous (hz : 0 < z.re) (hw : 0 < w.re) :
    Continuous (fun t => traceOf (H.A t) z w) := by
  rw [continuous_iff_continuousAt]
  intro r
  exact trace_tendsto (H.weight_local r) (fun a => (H.continuous a).tendsto r)
    tendsto_const_nhds tendsto_const_nhds hz hw

theorem part_continuous (i : Index) (hz : 0 < z.re) (hw : 0 < w.re) :
    Continuous (fun t => traceOf (restrictTo i (H.A t)) z w) := by
  rw [continuous_iff_continuousAt]
  intro r
  exact trace_tendsto ((H.weight_local r).mono fun _ ht => ht.restrict i)
    (fun a => (continuous_pi_iff.mp (H.continuous_part i) a).tendsto r)
    tendsto_const_nhds tendsto_const_nhds hz hw

theorem bound {B : ℝ → Label → ℂ} (hb : ∀ t, Small (B t) (fun x => weight t * H.C x))
    (hz : 0 < z.re) (hw : 0 < w.re) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℂ × ℂ in 𝓝 (z,w),
      ∀ t, ‖traceOf (B t) p.1 p.2‖ ≤ C * weight t := by
  obtain ⟨x,b,hx,he⟩ := compact_temps hz hw
  let D := H.C x * ((∑' a : Label, Real.exp (-x*a.rate)) * Real.exp (2*π*b/15))
  refine ⟨max D 1,lt_max_of_lt_right one_pos,?_⟩
  filter_upwards [he] with p hp
  intro t
  refine ((hb t).sum_bound hx hp.1 hp.2).trans ?_
  rw [mul_assoc,mul_comm (weight _)]
  exact mul_le_mul_of_nonneg_right (le_max_left D 1) (weight_pos _).le

def whole (t : ℝ) (z w : ℂ) :=
  if 0 < z.re ∧ 0 < w.re then traceOf (H.A t) z w else 0

theorem whole_eq (t : ℝ) (hz : 0 < z.re) (hw : 0 < w.re) :
    H.whole t z w = traceOf (H.A t) z w := ite_eq_left ⟨hz,hw⟩

def kernel : Kernel where
  F := H.whole
  part i t := traceOf (restrictTo i (H.A t))
  full t z w := (H.whole_eq _ z.property w.property).trans (trace_group (H.small t) z.property w.property)
  along i t z w := trace_along _ _ _ _
  exchange t z hz := by
    have hw : 0 < (conj z).re := by simpa using hz
    rw [H.whole_eq _ (inverse_pos hz) (inverse_pos hw),H.whole_eq _ hz hw,H.exchange _ _ hz]
  period t z w := by
    rw [H.whole_eq _ (advance z).property (retreat w).property,H.whole_eq _ z.property w.property]
    exact trace_period _ _ _
  continuous z w := by
    by_cases h : 0 < z.re ∧ 0 < w.re
    · simpa only [whole,ite_eq_left h] using H.full_continuous h.1 h.2
    simp only [whole,ite_eq_right h]
    exact continuous_const
  analytic t := by
    intro Z W u hx hy hz hw
    refine ((H.small t).analytic hx hy hz hw).congr ?_
    filter_upwards [positive_analytic hx hz,positive_analytic hy hw] with v hv hv'
    exact (H.whole_eq _ hv.2 hv'.2).symm
  bound z w hz hw := by
    obtain ⟨C,hC,h⟩ := H.bound H.small hz hw
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with p hp
    intro t
    unfold whole
    split
    · exact hp t
    rw [norm_zero]
    exact mul_nonneg hC.le (weight_pos t).le
  growth i z w := by
    obtain ⟨C,hC,h⟩ := H.bound (B := fun t => restrictTo i (H.A t))
      (fun t => (H.small t).restrict i) z.property w.property
    exact ⟨H.part_continuous i z.property w.property,C,hC,h.self_of_nhds⟩

end Annuli

end Quench.Potts.Three.Magnetic.Dilation

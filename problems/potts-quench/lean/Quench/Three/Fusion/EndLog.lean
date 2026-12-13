module

public import Quench.Three.Fusion.AtInfinity

/-!
# Logarithms of polynomial growth at the upper end

This class is closed under products and quotients. In particular a
function with a zero of finite order in the radial variable has such
a logarithm along the strip.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex Contour Inversion

def HasEndLog (f : ℂ → ℂ) :=
  ∃ A : ℂ → ℂ, QuadraticGrowth A ∧ ∀ᶠ t in upper, t ∈ strip → LogAt f A t

namespace HasEndLog

variable {f g : ℂ → ℂ}

theorem mul (h : HasEndLog f) (h' : HasEndLog g) :
    HasEndLog (fun t => f t * g t) := by
  obtain ⟨A,ha,h⟩ := h
  obtain ⟨B,hb,h'⟩ := h'
  refine ⟨_,ha.add hb,?_⟩
  filter_upwards [h,h'] with t ht ht' hs
  exact ⟨(ht hs).analytic.add (ht' hs).analytic,((ht hs).branch.add (ht' hs).branch).lifts⟩

theorem div (h : HasEndLog f) (h' : HasEndLog g) :
    HasEndLog (fun t => f t / g t) := by
  obtain ⟨A,ha,h⟩ := h
  obtain ⟨B,hb,h'⟩ := h'
  refine ⟨_,ha.sub hb,?_⟩
  filter_upwards [h,h'] with t ht ht' hs
  exact (ht hs).sub (ht' hs)

theorem pow (h : HasEndLog f) (n : ℕ) : HasEndLog (fun t => f t ^ n) := by
  obtain ⟨A,ha,h⟩ := h
  refine ⟨_,ha.const_mul (n:ℂ),?_⟩
  filter_upwards [h] with t ht hs
  refine ⟨analyticAt_const.mul (ht hs).analytic,?_⟩
  filter_upwards [(ht hs).lifts] with w hw
  rw [exp_nat_mul,hw]

theorem const (a : ℂ) (ha : a ≠ 0) : HasEndLog (fun _ => a) := by
  refine ⟨_,QuadraticGrowth.of_limit (tendsto_const_nhds (x := log a)),?_⟩
  exact Eventually.of_forall fun _ _ =>
    ⟨analyticAt_const,Eventually.of_forall fun _ => exp_log ha⟩

theorem radial_coord : HasEndLog radial :=
  ⟨_,QuadraticGrowth.identity.const_mul (frequency/3),Eventually.of_forall fun _ _ =>
    ⟨analyticAt_const.mul analyticAt_id,Eventually.of_forall fun _ => rfl⟩⟩

theorem congr (h : HasEndLog f) (he : f =ᶠ[upper] g) : HasEndLog g := by
  obtain ⟨A,ha,h⟩ := h
  refine ⟨A,ha,?_⟩
  filter_upwards [h,upper_local he] with t ht ht' hs
  exact (ht hs).congr ht'

theorem of_unit {u : ℂ → ℂ} (ha : AnalyticAt ℂ u 0) (hn : u 0 ≠ 0) :
    HasEndLog (fun t => u (radial t)) := by
  let A := fun x => log (u 0) + log (u x / u 0)
  have hs : u 0 / u 0 ∈ slitPlane := by rw [div_self hn]; exact one_mem_slitPlane
  have hh : AnalyticAt ℂ A 0 := analyticAt_const.add ((ha.div analyticAt_const hn).clog hs)
  have hd : Differentiable ℂ radial := fun w => (radial_diff w).differentiableAt
  refine ⟨A ∘ radial,QuadraticGrowth.of_limit (hh.continuousAt.tendsto.comp upper_radial),?_⟩
  filter_upwards [upper_radial.eventually hh.eventually_analyticAt,
    upper_local (upper_radial.eventually (ha.continuousAt.eventually_ne hn))] with t ht ht' _
  refine ⟨ht.comp (f := radial) (hd.analyticAt t),?_⟩
  filter_upwards [ht'] with w hw
  unfold Function.comp A
  rw [exp_add,exp_log hn,exp_log (div_ne_zero hw hn),mul_div_cancel₀ _ hn]

theorem of_order {u : ℂ → ℂ} {m : ℕ} (ha : AnalyticAt ℂ u 0) (hn : u 0 ≠ 0)
    (he : ∀ᶠ x in 𝓝 (0:ℂ), g x = x^m * u x) :
    HasEndLog (fun t => g (radial t)) := by
  refine ((radial_coord.pow m).mul (of_unit ha hn)).congr ?_
  filter_upwards [upper_radial.eventually he] with t ht
  exact ht.symm

end HasEndLog

end Quench.Potts.Three.Spectral
end

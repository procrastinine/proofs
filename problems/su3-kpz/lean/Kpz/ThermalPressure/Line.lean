import Kpz.ThermalPressure.EndEstimate
import Kpz.ThermalDefect.Rectangle

/-!
# Real derivatives of the affine pressure from a common complex germ
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


structure LocalLine (f : ℝ → ℂ) (t : ℝ) (g : ℂ → ℂ) : Prop where
  holomorphic : AnalyticAt ℂ g 0
  values : ∀ u : ℝ, g u = f (t+u)

namespace LocalLine

variable {f : ℝ → ℂ} {t : ℝ} {g : ℂ → ℂ} (h : LocalLine f t g)

include h

lemma value : g 0 = f t := by simpa using h.values 0

lemma extension (u : ℝ) (hu : AnalyticAt ℂ g (u:ℂ)) :
    HasDerivAt f (deriv g (u:ℂ)) (t+u) := by
  have hd := hu.differentiableAt.hasDerivAt.comp_ofReal
  have ht : HasDerivAt (fun x => x - t) 1 (t+u) := (hasDerivAt_id' _).sub_const _
  have hg : HasDerivAt (fun x : ℝ => g x) (deriv g (u:ℂ)) (t+u-t) := by simpa using hd
  have he := hg.scomp (h:=fun x => x-t) (t+u) ht
  simpa [Function.comp_def,h.values] using he

lemma derivative : HasDerivAt f (deriv g 0) t := by
  simpa using h.extension 0 (by simpa using h.holomorphic)

lemma second : HasDerivAt (deriv f) (deriv (deriv g) 0) t := by
  have hd : HasDerivAt (fun x : ℝ => deriv g x) (deriv (deriv g) 0) 0 := by
    simpa using (show AnalyticAt ℂ (deriv g) ((0:ℝ):ℂ) by
      simpa using h.holomorphic.deriv).differentiableAt.hasDerivAt.comp_ofReal
  have ht : HasDerivAt (fun x => x - t) 1 t := (hasDerivAt_id' _).sub_const _
  rw [←sub_self t] at hd
  have he : HasDerivAt (fun x : ℝ => deriv g ((x-t:ℝ):ℂ)) (deriv (deriv g) 0) t := by
    simpa only [Function.comp_def,one_smul] using hd.scomp (h:=fun x => x-t) t ht
  refine he.congr_of_eventuallyEq ?_
  have hn : Tendsto (fun x : ℝ => ((x-t:ℝ):ℂ)) (𝓝 t) (𝓝 0) := by
    simpa using (show Continuous (fun x : ℝ => ((x-t:ℝ):ℂ)) by fun_prop).tendsto t
  filter_upwards [hn.eventually h.holomorphic.eventually_analyticAt] with x hx
  simpa using (h.extension (x-t) hx).deriv

lemma first_log : slope g = deriv f t / f t := by rw [slope,h.value,h.derivative.deriv]

lemma second_log (hf : f t ≠ 0) :
    bend g = deriv (fun x => deriv f x / f x) t := by
  change bend g = deriv (deriv f / f) t
  rw [(h.second.div h.derivative hf).deriv,bend,slope,h.value,h.derivative.deriv]
  field_simp

end LocalLine

variable {η θ : Bond d} {t : ℝ} {r C : ℝ}

lemma gauge_shift (η θ : Bond d) (X Y : Term α d) (t u : ℝ) :
    gauge (affineBond η θ t) θ u (X + (t:ℂ) • Y) Y = gauge η θ (t+u:ℝ) X Y := by
  rw [gauge_real,gauge_real,affineBond_shift,Complex.ofReal_add,add_smul,add_assoc]

lemma gauge_line (P : Curve d) (w : ℂ)
    (h : Disk (affineBond η θ t) θ r C)
    (hm : ‖centred (P.A w + (t:ℂ) • P.B w)‖ + ‖centred (P.B w)‖ ≤ 1) :
    LocalLine (fun x => (P.row x w).z (affineBond η θ x)) t
      (fun z => gauge (affineBond η θ t) θ z
        (centred (P.A w + (t:ℂ) • P.B w)) (centred (P.B w))) := by
  refine ⟨h.gauge_diff hm |>.analyticOnNhd isOpen_ball 0 (mem_ball_self h.radius),?_⟩
  intro u
  rw [gauge_real,affineBond_shift,Row.z]
  change limit _ 1 (centreMap _ _ _ + (u:ℂ) • centreMap _ _ _) =
    limit _ 1 (centreMap _ _ (P.A w + ((t+u:ℝ):ℂ) • P.B w))
  rw [←map_smul,←map_add,Complex.ofReal_add,add_smul,add_assoc]

end Kpz.ThermalPressure

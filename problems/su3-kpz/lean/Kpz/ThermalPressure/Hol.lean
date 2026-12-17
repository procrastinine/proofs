import Kpz.ThermalPressure.Radial

/-!
# Holomorphic combinations of the rapidity fields
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Metric
open scoped ComplexConjugate

lemma tip_small : ‖tip‖ ≤ 1 := by norm_num [tip,norm_div]

lemma broadcast {F : ℂ → ℂ} (hf : AnalyticAt ℂ F (starRingEnd ℂ z)) :
    AnalyticAt ℂ (fun w => conj (F (conj w))) z := by
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  refine DifferentiableOn.analyticOnNhd (s:=ball z r) ?_ isOpen_ball _ (mem_ball_self hr)
  intro w hw
  have hv : conj w ∈ ball (conj z) r := by
    rw [mem_ball,dist_eq_norm,←map_sub,Complex.norm_conj]
    exact (show ‖w-z‖ < r from by rwa [mem_ball,dist_eq_norm] at hw)
  have ha := (hd hv).differentiableAt.conj_conj
  rw [starRingEnd_self_apply] at ha
  exact ha.differentiableWithinAt

namespace Hol

variable {F G : Family d}

lemma add (h : Hol F) (g : Hol G) : Hol (F+G) :=
  (Remote.and h g).mono fun _ _ he => he.1.add he.2

lemma sub (h : Hol F) (g : Hol G) : Hol (F-G) :=
  (Remote.and h g).mono fun _ _ he => he.1.sub he.2

lemma mul (h : Hol F) (g : Hol G) : Hol (F*G) :=
  (Remote.and h g).mono fun _ _ he => he.1.mul he.2

lemma exp (h : Hol F) : Hol (fun i z => Complex.exp (F i z)) :=
  Remote.mono h fun _ _ he => he.cexp

lemma smul (h : Hol F) (c : ℂ) : Hol (c • F) :=
  Remote.mono h fun _ _ he => (analyticAt_const (v:=c)).fun_mul he

lemma const (a : RowIndex d → ℂ) : Hol (fun i _ => a i) :=
  Remote.all fun _ _ => analyticAt_const

lemma hor (h : Hol F) : Hol (hor F) :=
  (Remote.around h).mono fun i _ he =>
    Finset.analyticAt_fun_sum _ fun j hj => he j (hor_touching i j hj)

lemma ver (h : Hol F) : Hol (ver F) :=
  (Remote.around h).mono fun i _ he =>
    Finset.analyticAt_fun_sum _ fun j hj => he j (ver_touching i j hj)

lemma rim (h : Hol F) : Hol (rim F) := by
  refine (Remote.nearby h).mono fun i z he => ?_
  have ht := self_touching i
  have hg := he i ht.1 ht.2
  have hx := hg (z+tip) (by simpa using tip_small)
  have hy := hg (z-tip) (by simpa [sub_eq_add_neg] using tip_small)
  exact (hx.comp (f:=fun u => u+tip) (analyticAt_id.fun_add analyticAt_const)).add
    (hy.comp (f:=fun u => u-tip) (analyticAt_id.fun_sub analyticAt_const))

lemma defect (h : Hol F) : Hol (defect F) := by
  exact h.rim.sub (((const fun i => 1-(base i:ℂ)).mul h.hor).add
    ((const fun i => (base i:ℂ)).mul h.ver))

lemma conjugate (h : Hol F) : Hol (fun i z => conj (F i (conj z))) := by
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨C,hC,fun i z hz => broadcast ?_⟩
  apply hh
  simpa [scale] using hz

lemma reflection (h : Hol F) (hr : Remote fun i z => ∀ x : ℝ, z = x → (F i z).im = 0) :
    Remote fun i z => F i z = conj (F i (conj z)) := by
  refine h.ext h.conjugate (hr.mono fun i z he x hz => ?_)
  specialize he x hz
  subst z
  apply Complex.ext <;> simp [he]

end Hol

end Kpz.ThermalPressure

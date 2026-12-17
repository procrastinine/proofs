import Kpz.ThermalPressure.WeakRegular
import Kpz.ThermalPressure.WeakSource
import Kpz.ThermalPressure.GreenCharge

/-!
# The adjoint Green identity on the entire axis
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open scoped ContDiff
open ThermalHierarchy

variable {F G M X P : Family d} {site : RowIndex d}
variable {D E : (ℝ → ℂ) → ℂ}

lemma closed_smooth (h : ∀ i z, Jet.Strip.inside z → AnalyticAt ℂ (F i) z) :
    SmoothAxis F := fun i u => h i u (inside_real u)

lemma WeakGreen.charge (h : WeakGreen site M P D)
    (ha : ∀ i z, Jet.Strip.inside z → AnalyticAt ℂ (F i) z) (hg : SmoothAxis G)
    (hf : ∀ i (u : ℝ), rim F i u = (hor F + G - P : Family d) i u) :
    WeakGreen site (charge F M) G D := by
  intro i
  have hs (z) (hz : Jet.Strip.inside z) :
      AnalyticAt ℂ ((ver F-hor F : Family d) i) z :=
    (Finset.analyticAt_fun_sum (V i) fun j _ => ha j z hz).sub
      (Finset.analyticAt_fun_sum (H i) fun j _ => ha j z hz)
  have ht := (weak_regular hs).add (h i)
  rw [zero_add] at ht
  have hp := ((closed_smooth ha).charge h.smooth).sub hg
  refine ht.congr (fun x =>
    (Finset.analyticAt_fun_sum (H i) fun j _ => hp j x).add
      (Finset.analyticAt_fun_sum (V i) fun j _ => hg j x)) ?_
  intro x
  have he : stripSum ((ver F-hor F : Family d) i) (1/2) x =
      rim (ver F-hor F) i x := by
    simp only [stripSum,rim,show Complex.I*((1/2:ℝ):ℂ) = tip by unfold tip;push_cast;ring]
  rw [Pi.add_apply,he]
  exact charge_edge (fun j _ => hf j x)

lemma WeakGreen.tangent (h : WeakGreen site M (priorWeight*M) D)
    (ha : ∀ i z, Jet.Strip.inside z → AnalyticAt ℂ (F i) z) (hg : SmoothAxis P)
    (hf : ∀ i (u : ℝ), defect F i u = ((P-priorWeight)*ThermalPressure.charge F M : Family d) i u) :
    WeakGreen site (ThermalPressure.charge F M) (P * ThermalPressure.charge F M) D := by
  have hc := (closed_smooth ha).charge h.smooth
  refine h.charge ha (fun j x => (hg j x).mul (hc j x)) ?_
  intro j x
  apply correct_edge
  rw [hf,sub_mul]

end Kpz.ThermalPressure

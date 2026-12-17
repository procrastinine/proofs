import Kpz.ThermalState.FusionHessian
import Kpz.Profile.JetScale

/-!
# A scalar convolution identity for the curvature
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


/-- Uniform decay at infinity, including the two edges of the strip. -/
def Decays (F : Family d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ i z, Jet.Strip.inside z →
    L ≤ width i + |z.re| → ‖F i z‖ ≤ ε

structure OnStrip (F : Family d) : Prop where
  regular : ∀ i z, Jet.Strip.inside z → AnalyticAt ℂ (F i) z
  bounded : ∀ i, ∃ C : ℝ, ∀ z, Jet.Strip.inside z → ‖F i z‖ ≤ C

variable {F : Family d}

lemma Decays.onStrip (h : Decays F)
    (ha : ∀ i z, Jet.Strip.inside z → AnalyticAt ℂ (F i) z) : OnStrip F := by
  obtain ⟨L,hL⟩ := h 1 one_pos
  refine ⟨ha,?_⟩
  intro i
  let S := Metric.closedBall (0:ℂ) (|L|+1) ∩ {z | Jet.Strip.inside z}
  have hc : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le Complex.continuous_im.abs continuous_const)
  have hn : S.Nonempty := ⟨0,by simp [S,Jet.Strip.inside]; positivity⟩
  have hf : ContinuousOn (fun z => ‖F i z‖) S :=
    fun z hz => (ha i z hz.2).continuousAt.norm.continuousWithinAt
  obtain ⟨x,_,hx⟩ := hc.exists_isMaxOn hn hf
  refine ⟨max 1 ‖F i x‖,fun z hz => ?_⟩
  by_cases hu : L ≤ width i + |z.re|
  · exact le_max_of_le_left (hL _ _ hz hu)
  refine le_max_of_le_right (hx (show z ∈ S from ⟨?_,hz⟩))
  rw [Metric.mem_closedBall,dist_zero_right]
  unfold Jet.Strip.inside at hz
  linarith [width_pos i,le_abs_self L,Complex.norm_le_abs_re_add_abs_im z]

namespace OnStrip

variable (h : OnStrip F)

include h

lemma continuous (i : RowIndex d) : Continuous (realPart F i) := by
  refine Complex.continuous_re.comp (show Continuous (fun u : ℝ => F i u) from ?_)
  exact continuous_iff_continuousAt.mpr fun u =>
    (h.regular i _ (inside_real u)).continuousAt.comp
      (Complex.continuous_ofReal.continuousAt (x:=u))

lemma edge_continuous (i : RowIndex d) : Continuous (edgeValue F i) := by
  unfold edgeValue
  apply Continuous.add <;> apply Complex.continuous_re.comp
  · exact continuous_iff_continuousAt.mpr fun u =>
      (h.regular i _ (inside_top u)).continuousAt.comp (f:=fun v : ℝ => (v:ℂ)+Complex.I/2)
        ((Complex.continuous_ofReal.add continuous_const).continuousAt (x:=u))
  · exact continuous_iff_continuousAt.mpr fun u =>
      (h.regular i _ (inside_bottom u)).continuousAt.comp (f:=fun v : ℝ => (v:ℂ)-Complex.I/2)
        ((Complex.continuous_ofReal.sub continuous_const).continuousAt (x:=u))

lemma edge_bounded (i : RowIndex d) : ∃ C, ∀ u, |edgeValue F i u| ≤ C := by
  obtain ⟨C,hC⟩ := h.bounded i
  exact ⟨C+C,fun u => (abs_add_le _ _).trans (add_le_add
    ((Complex.abs_re_le_norm _).trans (hC _ (inside_top u)))
    ((Complex.abs_re_le_norm _).trans (hC _ (inside_bottom u))))⟩

lemma edge_integrable (i : RowIndex d) (x : ℝ) :
    Integrable (fun y => Jet.strip (x-y) * edgeValue F i y) := by
  obtain ⟨C,hC⟩ := h.edge_bounded i
  exact Jet.extend_integrand (h.edge_continuous _).measurable hC x

lemma extend (i : RowIndex d) :
    realPart F i = Jet.extend (edgeValue F i) := by
  obtain ⟨C,hC⟩ := h.bounded i
  have hc := (norm_nonneg _).trans (hC _ (inside_real 0))
  have hb : Jet.Strip.Bounds (F i) 1 C :=
    ⟨one_pos,le_rfl,hc,h.regular i,fun z hz =>
      (hC z hz).trans (le_mul_of_one_le_right hc (one_le_exp (abs_nonneg _)))⟩
  funext x
  rw [realPart,← hb.extension x,Jet.extend]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  have hn : Jet.Strip.edge y (-1/2) = (y:ℂ)-Complex.I/2 := by
    unfold Jet.Strip.edge; push_cast; ring
  have hp : Jet.Strip.edge y (1/2) = (y:ℂ)+Complex.I/2 := by
    unfold Jet.Strip.edge; push_cast; ring
  simp only [Jet.Strip.density,Jet.initial,ite_true,div_one,Jet.Strip.sides,hn,hp,
    Complex.add_re,edgeValue,Jet.strip_symm y x]
  ring

end OnStrip

end Kpz.ThermalState.Fusion

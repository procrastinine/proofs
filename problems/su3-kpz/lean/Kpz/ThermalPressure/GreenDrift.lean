import Kpz.ThermalPressure.GreenBalance

/-!
# Second-difference estimates and the extra power at a cancellation
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {X Y F P : Family d} {p q : ℕ} {J : ℂ}

lemma tiltJet_smooth {Z : ℝ → Family d} {site : RowIndex d}
    {atoms : AtomTable} {edge : ℕ → ℂ → ℂ} (h : Regular Z)
    (hm : SourceModel site atoms edge) (a c : ThermalHierarchy.Flows) (t : ℝ) :
    SmoothAxis (mixedWeight (tiltJet Z (siteSource site atoms edge) a c t 0)) := by
  let F := tiltJet Z (siteSource site atoms edge) a c t 0
  intro i u
  have hi : AnalyticAt ℂ (increment F i) u :=
    (analyticAt_const (v:=priorWeight i u)).fun_mul
      ((tiltJet_regular h hm a c t 0 i u).cexp.fun_sub analyticAt_const)
  have hn : 1 + increment F i u ≠ 0 := by
    unfold F
    rw [real_increment (tiltJet_value h hm a c t i u)]
    exact Complex.ofReal_ne_zero.mpr (mix_pos (base_mem i) _).ne'
  have hv := ((analyticAt_const (v:=(1:ℂ))).fun_add hi).inv hn
  exact (analyticAt_const (v:=priorWeight i u)).fun_add
    (((analyticAt_const (v:=1-priorWeight i u)).fun_mul hi).mul hv)

lemma GreenBalance.drift (h : GreenBalance P F) (hp : SmoothAxis P) (hf : SmoothAxis F)
    (hy : Hol Y) (he : AtAxis fun i u => Y i u = F i u) (hg : Growth p q Y) :
    AxisBound p (q+2) (greenDrift P F) := by
  obtain ⟨X,hx,ha,hb⟩ := h
  have ht := hy.identity hx ((he.and ha).mono fun i u hh => hh.1.trans hh.2.symm)
  exact ((hg.congr ht).central hx).axis (hp.drift hf) hb

theorem GreenExpansion.drift (h : GreenExpansion F J)
    (hf : SmoothAxis F) (hp : SmoothAxis P) (j : ℕ) (he : GreenBalance P (species F j)) :
    AxisBound 2 (6+j) (greenDrift P (species F j)) := by
  obtain ⟨Y,hy,ha,hb⟩ := h
  have hg : Growth 2 4 (greenFamily (d:=d)) :=
    Growth.from_tail fun a => by
      refine (green_bound a 0).congr (Large.of_forall fun _ _ => ?_)
      simp [species]
  have hY : Growth 2 4 Y := by
    simpa using (hb.size.relax (s:=4) (r:=2) (by decide) (by decide)).add (hg.smul J)
  rw [show 6+j = 4+j+2 by omega]
  exact he.drift hp (hf.jet j) (ha.jet_analytic j) (hy.derivatives j) (hY.jet ha j)

/-- The conclusion applies also after taking a linear combination
whose leading coefficients sum to zero. -/
theorem GreenExpansion.cancel (h : GreenExpansion F 0)
    (hf : SmoothAxis F) (hp : SmoothAxis P) (j : ℕ) (he : GreenBalance P (species F j)) :
    AxisBound 1 (6+j) (greenDrift P (species F j)) := by
  obtain ⟨Y,hy,ha,hb⟩ := h
  rw [zero_smul,sub_zero] at hb
  have hY := hb.size.relax (s:=4) (r:=1) (by decide) (by decide)
  rw [show 6+j = 4+j+2 by omega]
  exact he.drift hp (hf.jet j) (ha.jet_analytic j) (hy.derivatives j) (hY.jet ha j)


end Kpz.ThermalPressure

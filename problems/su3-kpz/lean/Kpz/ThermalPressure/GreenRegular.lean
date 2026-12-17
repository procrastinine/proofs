import Kpz.ThermalPressure.AxisBound

/-!
# Real-axis germs of the hierarchy weights
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Metric

lemma pair_axis {r : ℝ} (hr : 0 < r) (u : ℝ) : AnalyticAt ℂ (pairPhase r) u :=
  (phase_regular u r (by simp [hr.ne'])).fun_sub (phase_regular u (-r) (by simp [hr.ne']))

lemma green_regular (d : ℕ) : SmoothAxis (greenFamily (d:=d)) := by
  rintro ⟨a,n⟩ u
  have hm := pair_axis (r:=((axis n a - 1 : ℤ) : ℝ)/2)
    (half_pos (by exact_mod_cast (show 0 < axis n a - 1 by unfold axis;omega))) u
  have hp := pair_axis (r:=((axis n a + 1 : ℤ) : ℝ)/2)
    (half_pos (by exact_mod_cast (show 0 < axis n a + 1 by unfold axis;omega))) u
  unfold greenFamily fundamental reduced
  simp only [view,seed,kernel,map_smul,map_sub,smul_eq_mul,read_atom]
  apply AnalyticAt.fun_mul analyticAt_const
  apply AnalyticAt.fun_div _ analyticAt_const (Complex.ofReal_ne_zero.mpr (size_pos _ _).ne')
  exact analyticAt_const.fun_mul (analyticAt_const.fun_mul
    ((analyticAt_const.fun_mul hm).fun_sub (analyticAt_const.fun_mul hp)))

lemma jet_regular {Z : ℝ → Family d} (h : Regular Z) (t : ℝ) (j : Fin 3) :
    SmoothAxis (jets Z t j) := by
  intro i u
  fin_cases j
  · have he : Z t i u ∈ Complex.slitPlane := Or.inl (h.positive t i u).1
    exact (analyticAt_clog he).fun_comp (h.holomorphic.slice t i (inside_real u))
  · exact h.first.slice t i (inside_real u)
  · exact h.second.slice t i (inside_real u)

lemma source_regular {site : RowIndex d} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}
    (h : SourceModel site atoms edge) (c : ThermalHierarchy.Flows) :
    SmoothAxis (rationalSource (siteSource site atoms edge) c) := by
  intro i u
  unfold rationalSource
  simp only [Finset.sum_apply,Pi.smul_apply]
  apply Finset.analyticAt_sum
  intro j _
  exact (source_jets h i u j).1.const_smul

variable {F G : Family d}

lemma Agrees.germ (h : Agrees F G) :
    AtAxis fun i u => F i =ᶠ[𝓝 (u:ℂ)] G i := by
  refine (Remote.disk h).mono fun i z he u hu => ?_
  subst z
  obtain ⟨r,_,hr,hb⟩ := he
  have hn : ∀ᶠ w : ℂ in 𝓝 u, |w.im| < 1/2 :=
    (Complex.continuous_im.abs.continuousAt.eventually (gt_mem_nhds (by simp)))
  filter_upwards [isOpen_ball.mem_nhds hr,hn] with w hw ht
  exact hb w hw ht.le

lemma Agrees.derivatives (h : Agrees F G) (j : ℕ) :
    AtAxis fun i u => species F j i u = species G j i u :=
  h.germ.mono fun _ _ he => he.iteratedDeriv_eq j


end Kpz.ThermalPressure

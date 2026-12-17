import Kpz.ThermalPressure.GreenRelation

/-!
# Differentiation of the shifted Green relation
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Metric

variable {F G X Y : Family d}

lemma GreenRelation.derive (h : GreenRelation F G)
    (hf : Remote fun i z => HasDerivAt (F i) (X i z) z)
    (hg : Remote fun i z => HasDerivAt (G i) (Y i z) z) :
    GreenRelation X Y := by
  refine ((Remote.disk h).and ((hf.and hg).nearby)).mono ?_
  intro i z he
  obtain ⟨r,_,hr,hh⟩ := he.1
  have hc : rim F i =ᶠ[𝓝 z] (hor (F-G) i + ver G i) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨_,isOpen_ball.mem_nhds hr,hh⟩
  have ha := he.2 i (self_touching i).1 (self_touching i).2
  have hp := (ha (z+tip) (by simpa using tip_small)).1
  have hm := (ha (z-tip) (by simpa [sub_eq_add_neg] using tip_small)).1
  have hp' : HasDerivAt (fun w => F i (w+tip)) (X i (z+tip)) z := by
    simpa using! hp.comp (h₂:=F i) (h:=fun w => w+tip) z ((hasDerivAt_id' z).add_const tip)
  have hm' : HasDerivAt (fun w => F i (w-tip)) (X i (z-tip)) z := by
    simpa using! hm.comp (h₂:=F i) (h:=fun w => w-tip) z ((hasDerivAt_id' z).sub_const tip)
  have hl : HasDerivAt (rim F i) (rim X i z) z := hp'.add hm'
  have hs (j : RowIndex d) (hj : touching i j) := he.2 j hj.1 hj.2 z (by simp)
  have ht : HasDerivAt (hor (F-G) i) (hor (X-Y) i z) z :=
    HasDerivAt.fun_sum (u:=H i) fun j hj =>
      let e := hs j (hor_touching i j hj)
      e.1.sub e.2
  have hv : HasDerivAt (ver G i) (ver Y i z) z :=
    HasDerivAt.fun_sum (u:=V i) fun j hj => (hs j (ver_touching i j hj)).2
  exact hl.unique ((ht.add hv).congr_of_eventuallyEq hc)

lemma GreenRelation.shift_derivatives (h : GreenRelation F (priorWeight*F))
    (hf : Hol F) (j : ℕ) :
    GreenRelation (species F j) (priorWeight * species F j) := by
  induction j with
  | zero => simpa only [show species F 0 = F by funext i; simp [species]] using h
  | succ j ih =>
    have he : Remote fun i z => HasDerivAt (species F j i) (species F (j+1) i z) z := by
      refine Remote.mono (hf.jet_analytic j) fun i z hz => ?_
      simp only [species,iteratedDeriv_succ]
      exact hz.differentiableAt.hasDerivAt
    exact ih.derive he (he.mono fun i _ he => he.const_mul (base i:ℂ))

lemma rational_relation {site : RowIndex d} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}
    (h : SourceModel site atoms edge) (c : ThermalHierarchy.Flows) :
    GreenRelation (rationalSource (siteSource site atoms edge) c)
      (priorWeight * rationalSource (siteSource site atoms edge) c) := by
  rw [rationalSource,Finset.mul_sum]
  apply GreenRelation.sum
  intro j _
  rw [mul_smul_comm]
  exact ((source_relation h).shift_derivatives (far_source h) _).smul _


end Kpz.ThermalPressure

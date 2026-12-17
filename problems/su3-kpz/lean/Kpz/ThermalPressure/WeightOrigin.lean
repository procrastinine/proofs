import Kpz.ThermalPressure.WeightLaw

/-!
# At the trace state the rapidity derivative commutes with the thermal equation
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {F X : Family d} {J : ℂ}

lemma GreenBalance.prior (h : GreenBalance priorWeight F)
    (hx : Hol X) (ha : Agrees X F) : GreenRelation X (priorWeight*X) := by
  obtain ⟨Y,hy,he,hb⟩ := h
  have ht : Remote fun i z => Y i z = X i z :=
    hy.identity hx ((he.and (ha.derivatives 0)).mono fun i u hh => hh.1.trans (by
      simpa [species] using hh.2.symm))
  have hp := (weight_hol d).mul hy
  have hr : GreenRelation Y (priorWeight*Y) := by
    apply hy.rim.identity ((hy.sub hp).hor.add hp.ver)
    refine (Remote.and hb (Remote.around he)).mono ?_
    intro i z hs u hu
    subst z
    have hc := hs.1 u rfl
    have hm (j) (hj : touching i j) := hs.2 j hj u rfl
    have hh : hor ((1-priorWeight)*F) i u = hor (Y-priorWeight*Y) i u := by
      rw [sub_mul,one_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Pi.sub_apply,Pi.mul_apply,hm j (hor_touching i j hj)]
    have hv : ver (priorWeight*F) i u = ver (priorWeight*Y) i u := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Pi.mul_apply,hm j (ver_touching i j hj)]
    simp only [greenDrift,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,hh,hv,
      hm i (self_touching i),sub_left_inj] at hc
    exact hc
  exact hr.congr ht (ht.mono fun i z e => congrArg (priorWeight i z * ·) e)

lemma WeightLaw.prior (h : WeightLaw priorWeight F 0 J) (j : ℕ) :
    WeightLaw priorWeight F j J := by
  have hb : GreenBalance priorWeight F := by
    simpa only [show species F 0 = F by funext i; simp [species]] using h.balance
  obtain ⟨X,ha,hx,_⟩ := h.expansion
  exact ⟨h.probability,h.regular,h.smooth,h.expansion,
    ((hb.prior hx ha).shift_derivatives hx j).balance (hx.jet_analytic j)
      (ha.derivatives j) (Remote.all fun _ _ _ _ => rfl)⟩


end Kpz.ThermalPressure

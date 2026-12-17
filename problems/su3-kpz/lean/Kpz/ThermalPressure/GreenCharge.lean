import Kpz.ThermalPressure.GreenDifferentiate

/-!
# The adjoint Green relation follows from the homogeneous source equation
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {F G M P X Y : Family d}

/-- The interior Laplacians commute, so the cancellation at a single
site needs only the equations at its closest neighbours. -/
lemma charge_edge (hf : ∀ j, touching i j → rim F j z = (hor F + G - P) j z) :
    rim (ver F-hor F) i z + (hor (M-P)+ver P : Family d) i z =
      (hor (charge F M-G) + ver G : Family d) i z := by
  have hv : ver (rim F) i z = ver (hor F + G - P) i z :=
    Finset.sum_congr rfl fun j hj => hf j (ver_touching i j hj)
  have hh : hor (rim F) i z = hor (hor F + G - P) i z :=
    Finset.sum_congr rfl fun j hj => hf j (hor_touching i j hj)
  have heq : rim (ver F-hor F) = ver (rim F) - hor (rim F) := by
    rw [←rim_ver,←rim_hor]
    funext j w
    simp [rim]
    abel
  rw [heq,Pi.sub_apply,Pi.sub_apply,hv,hh]
  simp only [charge,hor_sub,ver_sub,hor_add,ver_add,hor_ver,Pi.add_apply,Pi.sub_apply]
  abel

lemma correct_edge (he : defect F i z = (G-priorWeight*charge F M : Family d) i z) :
    rim F i z = (hor F + G - priorWeight*M : Family d) i z := by
  simp only [defect,charge,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,priorWeight] at he ⊢
  linear_combination he

/-- Taking the difference of the neighbouring pressure sums turns
the probability at the current node into a probability at its neighbours. -/
lemma GreenRelation.charge (h : GreenRelation M P)
    (hf : Remote fun i z => rim F i z = (hor F + G - P) i z) :
    GreenRelation (ThermalPressure.charge F M) G := by
  refine (Remote.and h hf.around).mono fun i z he => ?_
  have heq : rim (ThermalPressure.charge F M) = rim (ver F - hor F) + rim M := by
    funext j w
    simp [rim,ThermalPressure.charge]
    abel
  rw [heq,Pi.add_apply,Pi.add_apply,he.1]
  exact charge_edge he.2

lemma GreenRelation.correct (h : GreenRelation M (priorWeight*M))
    (hf : Remote fun i z => defect F i z = (G-priorWeight*ThermalPressure.charge F M : Family d) i z) :
    GreenRelation (ThermalPressure.charge F M) G :=
  h.charge (hf.mono fun _ _ he => correct_edge he)

lemma GreenRelation.logarithm (h : GreenRelation M (priorWeight*M))
    (hf : Remote fun i z => defect F i z = correction (ThermalPressure.charge F M) i z) :
    GreenRelation (ThermalPressure.charge F M)
      (logp (increment (ThermalPressure.charge F M))) :=
  h.correct hf

lemma GreenRelation.tangent (h : GreenRelation M (priorWeight*M))
    (hf : Remote fun i z => defect F i z = (rate X * ThermalPressure.charge F M : Family d) i z) :
    GreenRelation (ThermalPressure.charge F M) (mixedWeight X * ThermalPressure.charge F M) := by
  refine h.correct ?_
  rw [mixedWeight,add_mul,add_sub_cancel_left]
  exact hf

lemma GreenRelation.congr (h : GreenRelation F G)
    (hf : Remote fun i z => F i z = X i z) (hg : Remote fun i z => G i z = Y i z) :
    GreenRelation X Y := by
  refine (Remote.and h (hf.and hg).nearby).mono fun i z he => ?_
  have hn (j) (hj : touching i j) := he.2 j hj.1 hj.2 z (by simp)
  have hv : ver G i z = ver Y i z :=
    Finset.sum_congr rfl fun j hj => (hn j (ver_touching i j hj)).2
  have hh : hor (F-G) i z = hor (X-Y) i z :=
    Finset.sum_congr rfl fun j hj =>
      congrArg₂ (· - ·) (hn j (hor_touching i j hj)).1 (hn j (hor_touching i j hj)).2
  rw [←hv,←hh,←he.1,rim,rim]
  have hp := he.2 i (self_touching i).1 (self_touching i).2
  rw [(hp (z+tip) (by simpa using tip_small)).1,
    (hp (z-tip) (by simpa [sub_eq_add_neg] using tip_small)).1]


end Kpz.ThermalPressure

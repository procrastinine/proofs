import Kpz.ThermalPressure.GreenLinearize

/-!
# The regular part of the shifted Green equation away from the source
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {X Y P Q F G : Family d}

/-- Only the large-rapidity extension is needed to estimate
the regular part. It need not cross the physical source pole. -/
def GreenBalance (P F : Family d) : Prop :=
  ∃ X, Hol X ∧ (AtAxis fun i u => X i u = F i u) ∧
    AtAxis fun i u => (rim X - (2:ℂ) • X : Family d) i u = greenDrift P F i u

lemma GreenRelation.balance (h : GreenRelation X (Q*X)) (hx : Hol X)
    (he : AtAxis fun i u => X i u = F i u) (hp : AtAxis fun i u => Q i u = P i u) :
    GreenBalance P F := by
  refine ⟨_,hx,he,(Remote.and h (Remote.around (he.and hp))).mono ?_⟩
  intro i z ht u hu
  subst z
  have hv : ver (Q*X) i u = ver (P*F) i u := by
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hf,hg⟩ := ht.2 j (ver_touching i j hj) u rfl
    exact congrArg₂ (· * ·) hg hf
  have hh : hor (X-Q*X) i u = hor ((1-P)*F) i u := by
    rw [sub_mul,one_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hf,hg⟩ := ht.2 j (hor_touching i j hj) u rfl
    simp only [Pi.sub_apply,Pi.mul_apply,hf,hg]
  simp only [greenDrift,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,ht.1,hv,hh,
    (ht.2 i (self_touching i) u rfl).1]

lemma GreenBalance.add (h : GreenBalance P F) (g : GreenBalance P G) :
    GreenBalance P (F+G) := by
  obtain ⟨X,hx,hf,ha⟩ := h
  obtain ⟨Y,hy,hg,hb⟩ := g
  refine ⟨X+Y,hx.add hy,(hf.and hg).mono fun _ _ e => congrArg₂ (·+·) e.1 e.2,?_⟩
  have hm : greenDrift P (F+G) = greenDrift P F + greenDrift P G := by
    rw [greenDrift,greenDrift,greenDrift,mul_add,mul_add,hor_add,ver_add,smul_add]
    abel
  refine (ha.and hb).mono fun i u he => ?_
  rw [hm,Pi.add_apply,Pi.add_apply,←he.1,←he.2]
  simp only [rim,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_add]
  abel

lemma GreenBalance.smul (h : GreenBalance P F) (c : ℂ) : GreenBalance P (c • F) := by
  obtain ⟨X,hx,hf,ha⟩ := h
  refine ⟨c • X,hx.smul c,hf.mono fun _ _ e => congrArg (c*·) e,ha.mono fun i u he => ?_⟩
  have hm : greenDrift P (c • F) i u = c*greenDrift P F i u := by
    simp only [greenDrift,mul_smul_comm,hor,ver,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Finset.mul_sum,mul_add,mul_sub]
    ring
  rw [hm,←he]
  simp only [rim,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma SmoothAxis.drift (hp : SmoothAxis P) (h : SmoothAxis F) :
    SmoothAxis (greenDrift P F) := by
  have hg : SmoothAxis (P*F) := fun i u => (hp i u).mul (h i u)
  have hv : SmoothAxis ((1-P)*F) := by rw [sub_mul,one_mul];exact h.sub hg
  intro i u
  exact ((Finset.analyticAt_fun_sum _ fun j _ => hv j u).add
    (Finset.analyticAt_fun_sum _ fun j _ => hg j u)).sub ((h.smul 2) i u)


end Kpz.ThermalPressure

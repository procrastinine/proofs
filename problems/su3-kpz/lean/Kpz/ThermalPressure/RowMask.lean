import Kpz.ThermalPressure.RowWeights

/-!
# Cutoff transition estimates for the thermal weights
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


namespace RowSum

variable {M : ℝ} {C : Cutoff} {i j : RowIndex d}

variable {P W X Y : Family d} {r p q : ℕ} {J : ℂ} {A : ℝ}

lemma boundary_eq (P W : Family d) (r : ℕ) (C : Cutoff) (hm : 1 ≤ M)
    (i : RowIndex d) (x : ℝ) :
    boundary C M (fun j => h P W r j x) i = bandDensity P W r C M (i,x) := by
  have hb : bandDensity P W r C M (i,x) =
      (C.atScale M (width i-1) - C.atScale M (width i))*h P W r (i.1,i.2-1) x +
      (C.atScale M (width i+1) - C.atScale M (width i))*h P W r (nextRow i) x := by
    simp only [bandDensity,bandWeight_apply,Complex.add_re,Complex.re_ofReal_mul,h,
      ThermalState.Fusion.realPart,Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
    rfl
  rw [hb,← width_next]
  have hp : 0 < M := by linarith
  rcases i with ⟨a,k⟩
  cases k with
  | zero =>
    simp [boundary,H,width,nextRow,C.scale_left hp hm,C.scale_left hp hp.le]
  | succ k =>
    have hv : (a,k+1+1) ∉ ({(a,k)} : Finset (RowIndex d)) := by simp [RowIndex]; omega
    have hw : width (a,k+1) - 1 = width (d:=d) (a,k) := by simp [width]
    simp [boundary,H,Finset.sum_insert hv,nextRow,hw]
    ring

def MaskStep (C : Cutoff) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ ⦃M : ℝ⦄, 1 ≤ M → ∀ ⦃s : ℝ⦄, 1 ≤ s →
    |C.atScale M s - C.atScale M (s+1)| ≤ D/s

lemma mask_step (C : Cutoff) : ∃ D : ℝ, MaskStep C D := by
  obtain ⟨D,hD,hd⟩ := cutoff_differences C
  refine ⟨2*D,by positivity,?_⟩
  intro M hm s hs
  have hp : 0 < M := by linarith
  by_cases he : 2*M ≤ s
  · rw [C.scale_right hp he,C.scale_right hp (by linarith),sub_self,abs_zero]
    positivity
  rw [abs_sub_comm]
  exact (hd _ hp s).2.1.trans ((div_le_div_iff₀ hp (by linarith)).mpr
    (by nlinarith))

lemma Shape.mask (hw : Shape P W r J A) {D : ℝ} (hc : MaskStep C D)
    (hm : 1 ≤ M) (i : RowIndex d) (x : ℝ) :
    |increment C M (fun j => h P W r j x) i| ≤
      (D+1)*price A J i / (width i+|x|)^(4+r) := by
  have hs := width_pos i
  have hv := price_nonneg hw.nonneg J i
  have hd := hc.1
  have h₁ := hc.2 hm (width_one i)
  have h₂ : |C.atScale M (width i+1)| ≤ 1 :=
    abs_le.mpr ⟨(by norm_num : -(1:ℝ) ≤ 0).trans (C.range _).1,(C.range _).2⟩
  let w := fun j => h P W r j x
  rw [show increment C M w i =
      (C.atScale M (width i) - C.atScale M (width i+1))*w i -
       C.atScale M (width i+1)*(w (nextRow i)-w i) by unfold increment;rw [width_next];ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h₁ (hw.along i x) (abs_nonneg _) (by positivity))
    (mul_le_mul h₂ (hw.step i x) (abs_nonneg _) zero_le_one)).trans_eq
      (by field_simp)

end RowSum

end Kpz.ThermalPressure

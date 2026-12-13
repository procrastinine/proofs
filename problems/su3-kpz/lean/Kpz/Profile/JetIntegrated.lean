import Kpz.Profile.WaveSmoothL1
import Kpz.Profile.JetSide

/-!
# Bringing the two boundary tests back to separation one

The integrated signed error is kept intact. For the absolute errors
the fourth moment of the strip density is sufficient.
-/
noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet
open Scatter.Cell

variable {d : ℕ}


namespace Strip
variable {V K t x : ℝ} {j : Fin 2}

structure Costs (V : ℝ) : Prop where
  pos : 0 < V
  weight : ∀ (t : ℝ), 1/2 ≤ t → t ≤ 1 → ∀ j : Fin 2,
    Integrable (fun y => |density j t y| * (1+|y|)^4) ∧
      (∫ y, |density j t y| * (1+|y|)^4) ≤ V
  difference : ∀ (t : ℝ), 1/2 ≤ t → t ≤ 1 → ∀ j : Fin 2,
    Integrable (fun y => density j t y - initial j y) ∧
      (∫ y, |density j t y - initial j y|) ≤ V*(1-t)

theorem costs : ∃ V, Costs V := by
  obtain ⟨A,hA,ha⟩ := density_cost
  obtain ⟨B,hB,hb⟩ := density_distance
  refine ⟨A+B,add_pos hA hB,fun t ht ht' j => ⟨(ha t ht ht' j).1,?_⟩,
    fun t ht ht' j => ⟨(hb t ht ht' j).1,?_⟩⟩
  · exact (ha t ht ht' j).2.trans (le_add_of_nonneg_right hB.le)
  · exact (hb t ht ht' j).2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hA.le) (sub_nonneg.mpr ht'))

private lemma recover {f g : ℝ → ℝ} {B : ℝ} (hf : AEStronglyMeasurable f volume)
    (hg : Integrable g) (h : ∀ u, |f u-g u| ≤ B * (|density j t (u-x)| * (1+|u-x|)^4))
    (hn : 0 ≤ B) (hw : Integrable (fun y => |density j t y| * (1+|y|)^4) ∧
      (∫ y, |density j t y| * (1+|y|)^4) ≤ V) :
    |(∫ u, f u) - ∫ u, g u| ≤ B * V := by
  obtain ⟨hi,hb⟩ := hw
  have hm : Integrable (fun u => B*(|density j t (u-x)| * (1+|u-x|)^4)) :=
    (hi.comp_sub_right x).const_mul _
  have ha : ∀ᵐ u ∂volume, ‖f u-g u‖ ≤ B*(|density j t (u-x)| * (1+|u-x|)^4) :=
    .of_forall fun u => (Real.norm_eq_abs _).le.trans (h u)
  have hi' : Integrable (fun u => f u-g u) := hm.mono' (hf.sub hg.aestronglyMeasurable) ha
  have hf' : Integrable f := by
    have hh : Integrable (fun u => f u - g u + g u) := hi'.add hg
    simpa using hh
  rw [←integral_sub hf' hg,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hm ha).trans ?_
  rw [integral_const_mul]
  have hh := integral_sub_right_eq_self (μ := volume) (fun y => |density j t y| * (1+|y|)^4) x
  exact mul_le_mul_of_nonneg_left (hh.le.trans hb) hn

theorem compare_integrals (j : Fin 2) {E : ℝ}
    (hw : Integrable (fun y => |density j t y| * (1+|y|)^4) ∧
      (∫ y, |density j t y| * (1+|y|)^4) ≤ V)
    (hdiff : Integrable (fun y => density j t y - initial j y) ∧
      (∫ y, |density j t y - initial j y|) ≤ E)
    {f r : ℝ → ℝ} (hf : Continuous f) (p : Response d) (i : RowIndex d)
    (hr : Integrable (fun u => density j t (u-x) * r u))
    {D : ℝ} (hd : |∫ u, density j t (u-x) * r u| ≤ D)
    (hk : 0 ≤ K)
    (h : ∀ u, |f u - p.outward i.1 i.2 u - r u| ≤ K * (1+|u-x|)^4) :
    |(∫ u, density j t (u-x) * f u) -
      ∫ u, initial j (u-x) * p.outward i.1 i.2 u| ≤ K*V+D+(2+d)*E := by
  let a := fun u => density j t (u-x) * p.outward i.1 i.2 u
  let b := fun u => initial j (u-x) * p.outward i.1 i.2 u
  let c := fun u => density j t (u-x) * r u
  let g := fun u => density j t (u-x) * f u
  obtain ⟨hi,hb⟩ := hdiff
  have h₁ : Integrable (fun u => initial j (u-x)) := (initial_integrable j).comp_sub_right x
  have h₂ : Integrable (fun u => density j t (u-x) - initial j (u-x)) :=
    hi.comp_sub_right x
  have h₃ : Integrable (fun u => density j t (u-x)) := by
    have h₄ : Integrable (fun u => density j t (u-x) - initial j (u-x) + initial j (u-x)) :=
      h₂.add h₁
    simpa using h₄
  have ha : Integrable a := p.outward_test _ _ h₃
  have hbi : Integrable b := p.outward_test _ _ h₁
  have hab : |(∫ u, a u) - ∫ u, b u| ≤ (2+d)*E := by
    rw [←integral_sub ha hbi,←Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (h₂.abs.const_mul (2+(d:ℝ))) (.of_forall fun u => ?_)).trans ?_
    · dsimp only [a,b]
      rw [←sub_mul,Real.norm_eq_abs,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (p.outward_abs _ _ _) (abs_nonneg _)
    · rw [integral_const_mul]
      have hh := integral_sub_right_eq_self (μ := volume) (fun y => |density j t y - initial j y|) x
      exact mul_le_mul_of_nonneg_left (hh.le.trans hb) (by positivity)
  have hg : Continuous g := ((density_cont j t).comp (continuous_id'.sub continuous_const)).mul hf
  have he : |(∫ u, g u) - ∫ u, a u + c u| ≤ K*V := by
    refine recover (x := x) (j := j) (g := fun u => a u + c u) hg.aestronglyMeasurable
      (ha.add hr) ?_ hk hw
    intro u
    unfold g a c
    rw [←sub_sub,←mul_sub,←mul_sub,abs_mul,mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (h u) (abs_nonneg _)
  have hci : Integrable c := hr
  rw [integral_add ha hci] at he
  change |∫ u, c u| ≤ D at hd
  change |(∫ u, g u) - ∫ u, b u| ≤ _
  rw [abs_le] at hab hd he ⊢
  constructor <;> linarith

theorem Costs.compare (hc : Costs V) (ht : 1/2 ≤ t) (ht' : t ≤ 1) (j : Fin 2)
    {f r : ℝ → ℝ} (hf : Continuous f) (p : Response d) (i : RowIndex d)
    (hr : Integrable (fun u => density j t (u-x) * r u))
    {D : ℝ} (hd : |∫ u, density j t (u-x) * r u| ≤ D)
    (hk : 0 ≤ K)
    (h : ∀ u, |f u - p.outward i.1 i.2 u - r u| ≤ K * (1+|u-x|)^4) :
    |(∫ u, density j t (u-x) * f u) -
      ∫ u, initial j (u-x) * p.outward i.1 i.2 u| ≤ K*V+D+(2+d)*(V*(1-t)) := by
  exact compare_integrals j (hc.weight t ht ht' j) (hc.difference t ht ht' j) hf p i hr hd hk h

end Strip
end Kpz.Profile.Cut.Jet

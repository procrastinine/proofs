module

public import Quench.Thermal.Profile

/-!
# Density in displacement and delay

The support of the two independent positive variables becomes the
interior of a cone. Their product density reduces to a single power of
the difference of two hyperbolic cosines.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
open scoped ENNReal

namespace Quench.Thermal

def coordinates (p : ℝ × ℝ) := (shift p,meanDelay p)

def delays (q : ℝ × ℝ) := (q.2+q.1,q.2-q.1)

def inside (x : ℝ) (q : ℝ × ℝ) :=
  (2*(cosh q.2 - cosh q.1)) ^ (-x) / mass x ^ 2

def wedge (x : ℝ) (q : ℝ × ℝ) :=
  if |q.1| < q.2 then ENNReal.ofReal (inside x q) else 0

theorem coordinates_continuous : Continuous coordinates := by
  unfold coordinates shift meanDelay
  fun_prop

theorem delays_coordinates (p : ℝ × ℝ) : delays (coordinates p) = p := by
  ext <;> simp only [delays,coordinates,shift,meanDelay] <;> ring

theorem coordinates_volume :
    (volume : Measure (ℝ × ℝ)).map coordinates = ENNReal.ofReal 2 • volume := by
  have hc : coordinates = (fun q : ℝ × ℝ => ((1:ℝ)/2) • q) ∘ realLab 0 := by
    ext <;> simp only [Function.comp_apply,coordinates,shift,meanDelay,realLab,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul] <;> ring
  have _ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  rw [hc, ← Measure.map_map (by fun_prop) (realLab_continuous _).measurable,realLab_volume,
    Measure.map_smul _ (by fun_prop),Measure.map_addHaar_smul volume (by norm_num : (1:ℝ)/2 ≠ 0),
    Module.finrank_prod,Module.finrank_self,smul_smul,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

variable {x : ℝ} {q : ℝ × ℝ}

theorem shape_product (x : ℝ) (hq : |q.1| < q.2) :
    shape x (q.2+q.1) * shape x (q.2-q.1) = (2*(cosh q.2-cosh q.1)) ^ (-x) := by
  have hy := abs_lt.mp hq
  let s := (q.2+q.1)/2
  let t := (q.2-q.1)/2
  have hs : 0 < s := by unfold s;linarith
  have ht : 0 < t := by unfold t;linarith
  have he : 2 * sinh s * (2 * sinh t) = 2 * (cosh q.2 - cosh q.1) := by
    have h₁ : cosh q.2 = cosh s * cosh t + sinh s * sinh t := by
      rw [← cosh_add,show s + t = q.2 by unfold s t;ring]
    have h₂ : cosh q.1 = cosh s * cosh t - sinh s * sinh t := by
      rw [← cosh_sub,show s - t = q.1 by unfold s t;ring]
    rw [h₁,h₂]
    ring
  rw [← he,mul_rpow (mul_pos zero_lt_two (sinh_pos_iff.mpr hs)).le
    (mul_pos zero_lt_two (sinh_pos_iff.mpr ht)).le]
  rfl

theorem inside_pos (hx : 0 < x) (hx' : x < 1) (hq : |q.1| < q.2) :
    0 < inside x q := by
  have := abs_lt.mp hq
  rw [inside,← shape_product x hq]
  exact div_pos (mul_pos (shape_pos x (by linarith)) (shape_pos x (by linarith)))
    (sq_pos_of_pos (mass_pos hx hx'))

private def positive (x : ℝ) := (Ioi (0:ℝ)).indicator (density x)

private theorem pair_density (x : ℝ) :
    (law x).prod (law x) = volume.withDensity (fun p => positive x p.1 * positive x p.2) := by
  have hm : Measurable (positive x) := (density_measurable _).indicator measurableSet_Ioi
  have he : law x = volume.withDensity (positive x) := by
    rw [positive,withDensity_indicator measurableSet_Ioi,law]
  rw [he,prod_withDensity hm hm]
  rfl

private theorem wedge_eq (hx : 0 < x) (hx' : x < 1) (q : ℝ × ℝ) :
    positive x (delays q).1 * positive x (delays q).2 = wedge x q := by
  by_cases hq : |q.1| < q.2
  · have h := abs_lt.mp hq
    have hy : 0 < q.2+q.1 := by linarith
    have hz : 0 < q.2-q.1 := by linarith
    simp only [wedge,ite_eq_left hq,delays,positive,indicator_of_mem (mem_Ioi.mpr hy),
      indicator_of_mem (mem_Ioi.mpr hz),density,inside]
    rw [← ENNReal.ofReal_mul (div_pos (shape_pos x hy) (mass_pos hx hx')).le,
      div_mul_div_comm,← sq,shape_product x hq]
  rw [wedge,ite_eq_right hq]
  by_cases hy : 0 < q.2+q.1
  · have hz : ¬0 < q.2-q.1 := fun hz => hq (abs_lt.mpr ⟨by linarith,by linarith⟩)
    simp only [delays,positive,indicator_of_notMem (show q.2-q.1 ∉ Ioi 0 from hz),mul_zero]
  · simp only [delays,positive,indicator_of_notMem (show q.2+q.1 ∉ Ioi 0 from hy),zero_mul]

theorem wedge_measurable (x : ℝ) : Measurable (wedge x) := by
  unfold wedge inside
  exact Measurable.ite (measurableSet_lt continuous_fst.abs.measurable measurable_snd)
    (by fun_prop) measurable_const

theorem wedge_finite (x : ℝ) (q : ℝ × ℝ) : wedge x q < ∞ := by
  unfold wedge
  split_ifs
  · exact ENNReal.ofReal_lt_top
  · exact ENNReal.zero_lt_top

theorem coordinates_density (hx : 0 < x) (hx' : x < 1) :
    ((law x).prod (law x)).map coordinates =
      ENNReal.ofReal 2 • volume.withDensity (wedge x) := by
  rw [← withDensity_smul_measure,← coordinates_volume]
  have hm := coordinates_continuous.measurable
  ext S hs
  rw [Measure.map_apply hm hs,pair_density,withDensity_apply _ (hm hs),withDensity_apply _ hs,
    setLIntegral_map hs (wedge_measurable x) hm]
  simp only [← wedge_eq hx hx',delays_coordinates]

end Quench.Thermal
end

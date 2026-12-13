module

public import Kpz.Profile.WaveSchurCenter

/-!
# The integral of the excess height

Splitting at the mean, the two boundary normalizations of the second
primitive evaluate the integral. The signed formula uses the same
primitive on both sides of the symmetry point in the tilt.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.Schur

open Painleve Axis

namespace Ray

variable {ι : Type*} {A : Zoom ι} {y : ℝ} (B : Ray A y)

lemma excess_integral :
    Integrable (fun s => B.primitive s - max (s-y^2) 0) ∧
    (∫ s, B.primitive s - max (s-y^2) 0) = B.a := by
  let f := fun s => B.primitive s - max (s-y^2) 0
  have hp : Continuous B.primitive := continuous_iff_continuousAt.mpr
    (fun x => (B.cumulative.first x).continuousAt)
  have hi : ∀ x, HasDerivAt B.height (B.primitive x) x :=
    fun x => by simpa only [one_mul] using B.primitive_height.first x
  have hf : Continuous f := hp.sub ((continuous_id.sub continuous_const).max continuous_const)
  have hl : EqOn f B.primitive (Iic (y^2)) := by
    intro x hx
    simp only [f,max_eq_right (sub_nonpos.mpr (mem_Iic.mp hx)),sub_zero]
  have hr : EqOn f (fun x => B.primitive x - (x-y^2)) (Ioi (y^2)) := by
    intro x hx
    simp only [f,max_eq_left (sub_nonneg.mpr (mem_Ioi.mp hx).le)]
  have hj (x : ℝ) : HasDerivAt (fun x => B.height x - (x-y^2)^2/2)
      (B.primitive x - (x-y^2)) x := by
    convert (hi x).sub ((((hasDerivAt_id' x).sub_const (y^2)).pow 2).div_const 2) using 1
    ring
  have hfl : IntegrableOn f (Iic (y^2)) := by
    apply ((integrableOn_exp_Iic (y^2)).const_mul (exp 9)).mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [hl hx, norm_of_nonneg (B.left_bounds x).1.1]
    exact (B.left_bounds x).1.2
  have hfr : IntegrableOn f (Ioi (y^2)) := by
    refine integrableOn_Ioi_deriv_of_nonneg (hj (y^2)).continuousAt.continuousWithinAt
      (fun x hx => by rw [hr hx]; exact hj x) ?_ B.primitive_height.right
    intro x hx
    rw [hr hx]
    exact (B.right_bounds ((sq_nonneg _).trans_lt (mem_Ioi.mp hx))).1.1
  have hf' : Integrable f := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a:=y^2), integrableOn_union]
    exact ⟨hfl,hfr⟩
  refine ⟨hf',?_⟩
  have hleft := integral_Iic_of_hasDerivAt_of_tendsto (hi (y^2)).continuousAt.continuousWithinAt
    (fun x _ => hi x) (hfl.congr_fun hl measurableSet_Iic) B.primitive_height.left
  have hright := integral_Ioi_of_hasDerivAt_of_tendsto (hj (y^2)).continuousAt.continuousWithinAt
    (fun x _ => hj x) (hfr.congr_fun hr measurableSet_Ioi) B.primitive_height.right
  change (∫ s, f s) = _
  rw [← integral_add_compl measurableSet_Iic hf' (s:= Iic (y^2)),compl_Iic,
    setIntegral_congr_fun measurableSet_Iic hl, setIntegral_congr_fun measurableSet_Ioi hr,
    hleft,hright]
  ring

end Ray

variable (T : Tilt)

theorem excess_height (y : ℝ) :
    Integrable (fun s => T.G |y| s - max (s-y^2) 0) ∧
    ReferenceIntegral 0 |y| (∫ s, T.G |y| s - max (s-y^2) 0) := by
  let A := Rectangle.zoom (x:=0) (by norm_num)
    (Ultrafilter.of Rectangle.toward) (Ultrafilter.of_le Rectangle.toward)
  let B := Ray.fixed A (abs_nonneg y)
  have h := B.excess_integral
  rw [(B.identify T (abs_nonneg y)).2.2.2.2,sq_abs] at h
  exact ⟨h.1, h.2.symm ▸ B.integral⟩

theorem edge_variance_integral (y : ℝ) :
    (∫ x, x^2 ∂(edgeLaw T y : Measure ℝ)) - y^4 =
      2*(∫ s, T.G |y| s - max (s-y^2) 0) := by
  have h := (Rectangle.exists_unique (abs_nonneg y)).unique
    (edge_variance T y) (excess_height T y).2
  linarith only [h]

end Kpz.Profile.Schur

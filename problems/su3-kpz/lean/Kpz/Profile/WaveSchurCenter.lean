module

public import Kpz.Profile.WaveSchurUniformMoments

/-!
# Centering the limiting law

At each finite mesh the mean and variance are obtained by the affine
change of variables from the integer law. The two moment limits identify
the normalization of the second primitive.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.Schur

open Painleve Axis

lemma Mesh.scaled_mean (M : Mesh) {y C : ℝ} (h : Tail.Bound (M.sample y) C) :
    (∫ x, x ∂(M.sample y : Measure ℝ)) = M.center (y*M.h/2) := by
  let t := y*M.h/2
  have hi : Integrable (fun x : ℝ => x) (M.scaledLaw t) := by
    simpa only [pow_one] using! h.integrable 1
  obtain ⟨_,hs,_,hm,_⟩ := Axis.probability M.length_pos.le t
  have hh := (hm.sub (hs.mul_left (2*M.L))).mul_left M.h
  rw [mul_one] at hh
  apply (M.hasSum_scaledLaw t hi).unique
  exact hh.congr_fun (fun i => by rw [s]; ring)

lemma Mesh.scaled_second (M : Mesh) {y C : ℝ} (h : Tail.Bound (M.sample y) C) :
    (∫ x, x^2 ∂(M.sample y : Measure ℝ)) =
      2*M.area (y*M.h/2)+(M.center (y*M.h/2))^2 := by
  let t := y*M.h/2
  obtain ⟨_,hs,_,hm,hv⟩ := Axis.probability M.length_pos.le t
  have hh := ((hv.mul_left (M.h^2)).add (hs.mul_left ((M.center t)^2))).add
    ((hm.sub (hs.mul_left (perimeter M.L t))).mul_left (2*M.h*M.center t))
  rw [show M.h^2*spread M.L t + (M.center t)^2 * 1 +
      2*M.h*M.center t*(perimeter M.L t - perimeter M.L t*1) =
      2*M.area t+(M.center t)^2 by rw [area]; ring] at hh
  apply (M.hasSum_scaledLaw t (h.integrable 2)).unique
  exact hh.congr_fun (fun i => by rw [s,center]; ring)

private lemma fine_sequence : ∃ M : ℕ → Mesh, Tendsto (fun i => (M i).h) atTop (𝓝 0) := by
  let : Rectangle.toward.IsCountablyGenerated := by unfold Rectangle.toward; infer_instance
  obtain ⟨v,hv⟩ := exists_seq_tendsto Rectangle.toward
  have hx : (0:ℝ) ∈ Icc (0:ℝ) 1.8 := by norm_num
  exact ⟨Rectangle.grid hx ∘ v,(Rectangle.step_limit hx).comp hv⟩

variable (T : Tilt)

private lemma edge_identity {y : ℝ} (hy : 0 ≤ y) :
    (∫ x, x ∂(edgeLaw T y : Measure ℝ)) = y^2 ∧
    ReferenceIntegral 0 y (((∫ x, x^2 ∂(edgeLaw T y : Measure ℝ))-y^4)/2) := by
  obtain ⟨M,hm⟩ := fine_sequence
  let A : Zoom ℕ := ⟨Ultrafilter.of atTop,M,hm.mono_left (Ultrafilter.of_le atTop)⟩
  let B := Ray.fixed A hy
  have h : (A.U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hb := tendsto_const_nhds (x:=y) (f:=(atTop : Filter ℕ))
  have hh := (sample_envelope hm hb).filter_mono h
  have h₁ := (power_limit T hm hb 1).mono_left h
  have h₂ := (power_limit T hm hb 2).mono_left h
  simp only [pow_one] at h₁
  refine ⟨tendsto_nhds_unique h₁ (B.center_limit.congr' ?_),?_⟩
  · filter_upwards [hh] with i hi using ((M i).scaled_mean hi).symm
  have he : (∫ x, x^2 ∂(edgeLaw T y : Measure ℝ)) = 2*B.a + (y^2)^2 := by
    apply tendsto_nhds_unique h₂
    refine ((B.area_limit.const_mul 2).add (B.center_limit.pow 2)).congr' ?_
    filter_upwards [hh] with i hi using ((M i).scaled_second hi).symm
  rw [he,show (2*B.a+(y^2)^2-y^4)/2 = B.a by ring]
  exact B.integral

theorem edge_mean (y : ℝ) : (∫ x, x ∂(edgeLaw T y : Measure ℝ)) = y^2 := by
  simpa only [edge_even, sq_abs] using (edge_identity T (abs_nonneg y)).1

theorem edge_variance (y : ℝ) :
    ReferenceIntegral 0 |y| (((∫ x, x^2 ∂(edgeLaw T y : Measure ℝ))-y^4)/2) := by
  simpa only [edge_even,show |y|^4=y^4 by simpa using Even.pow_abs (by decide : Even 4) y]
    using (edge_identity T (abs_nonneg y)).2

end Kpz.Profile.Schur

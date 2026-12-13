module

public import Kpz.Profile.WaveSchurArea
public import Kpz.Profile.WavePainleveIntegral

/-!
# Every cluster value is a normalized reference integral
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Ray

open Zoom
variable {ι : Type*} {A : Zoom ι} {y : ℝ} (B : Ray A y)


open Mesh Painleve

lemma left_bounds (s : ℝ) :
    (0 ≤ B.primitive s ∧ B.primitive s ≤ exp 9*exp s) ∧
    (0 ≤ B.height s ∧ B.height s ≤ 2*exp 9*exp s) := by
  have hn := A.atSite_track s
  have hp := B.primitive_limit _ _ hn
  have hh := B.height_limit _ _ hn
  have he := continuous_exp.continuousAt.tendsto.comp hn
  exact ⟨⟨ge_of_tendsto hp (.of_forall (fun i => (A.grid i).first_pos _ _)),
      le_of_tendsto_of_tendsto hp (he.const_mul (exp 9))
        (.of_forall (fun i => (A.grid i).first_left _ _))⟩,
    ⟨ge_of_tendsto hh (.of_forall (fun i => (A.grid i).second_pos _ _)),
      le_of_tendsto_of_tendsto hh (he.const_mul (2*exp 9))
        (.of_forall (fun i => (A.grid i).second_left _ _))⟩⟩

lemma right_bounds {s : ℝ} (hs : 0 < s) :
    (0 ≤ B.primitive s - (s-y^2) ∧ B.primitive s - (s-y^2) ≤ 4*tailCost (cap y)*exp (-s)) ∧
    (0 ≤ B.a + (s-y^2)^2/2 - B.height s ∧
      B.a + (s-y^2)^2/2 - B.height s ≤ 8*tailCost (cap y)*exp (-s)) := by
  have hn := A.atSite_track s
  have hp := (B.primitive_limit _ _ hn).sub (hn.sub B.center_limit)
  have hh := (B.area_limit.add (((hn.sub B.center_limit).pow 2).div_const 2)).sub
    (B.height_limit _ _ hn)
  have he := continuous_exp.continuousAt.tendsto.comp hn.neg
  refine ⟨⟨ge_of_tendsto hp (.of_forall (fun i => (A.grid i).excess_nonneg _ _)),?_⟩,
    ⟨ge_of_tendsto hh (.of_forall (fun i => (A.grid i).deficit_nonneg _ _)),?_⟩⟩
  · apply le_of_tendsto_of_tendsto hp (he.const_mul (4*tailCost (cap y)))
    filter_upwards [hn.eventually_const_lt hs,B.eventually_bounded] with i hi hbound
    exact (A.grid i).first_right hbound hi.le
  · apply le_of_tendsto_of_tendsto hh (he.const_mul (8*tailCost (cap y)))
    filter_upwards [hn.eventually_const_lt hs,B.eventually_bounded] with i hi hbound
    exact (A.grid i).second_right hbound hi.le

theorem cumulative : Cumulative B.U B.V y B.primitive := by
  refine ⟨Zoom.differentiates B.primitive_limit B.first_derivative,?_,?_⟩
  · have ht := tendsto_exp_atBot.const_mul (exp 9)
    rw [mul_zero] at ht
    exact squeeze_zero (fun s => (B.left_bounds s).1.1) (fun s => (B.left_bounds s).1.2) ht
  have ht := tendsto_exp_neg_atTop_nhds_zero.const_mul (4*tailCost (cap y))
  rw [mul_zero] at ht
  exact squeeze_zero' ((eventually_gt_atTop (0:ℝ)).mono fun _ hs => (B.right_bounds hs).1.1)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ hs => (B.right_bounds hs).1.2) ht

theorem primitive_height : Height (fun _ => 1) B.primitive y B.height B.a := by
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [one_mul]
    exact Zoom.differentiates B.height_limit B.second_derivative x
  · have ht := tendsto_exp_atBot.const_mul (2*exp 9)
    rw [mul_zero] at ht
    exact squeeze_zero (fun s => (B.left_bounds s).2.1) (fun s => (B.left_bounds s).2.2) ht
  have ht := tendsto_exp_neg_atTop_nhds_zero.const_mul (8*tailCost (cap y))
  rw [mul_zero] at ht
  have hl : Tendsto (fun s => B.a + (s-y^2)^2/2 - B.height s) atTop (𝓝 0) :=
    squeeze_zero' ((eventually_gt_atTop (0:ℝ)).mono fun _ hs => (B.right_bounds hs).2.1)
      ((eventually_gt_atTop (0:ℝ)).mono fun _ hs => (B.right_bounds hs).2.2) ht
  have hc := hl.const_sub B.a
  rw [sub_zero] at hc
  exact hc.congr' (.of_forall (fun s => by ring))

theorem integral : ReferenceIntegral 0 y B.a := by
  refine ⟨A.Q,A.D,fun _ => 0,fun _ => 1,B.U,B.V,B.primitive,B.height,A.solution,?_,
    B.lax,B.cumulative,B.primitive_height⟩
  exact ⟨⟨le_rfl,zero_le_one⟩,fun s => by simpa using hasDerivAt_const s (0:ℝ),
    fun s => by simpa using hasDerivAt_const s (1:ℝ),tendsto_const_nhds,tendsto_const_nhds,
    fun _ => zero_le_one⟩

end Ray

end Kpz.Profile.Schur

module

public import Kpz.Profile.WaveAngleLift
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Lifting a mean-square Lipschitz estimate

The continuous argument of a circle-valued path inherits its
mean-square Lipschitz bound with the same constant. Split the path
into short intervals and take the mesh size to zero separately for
each sample. Fatou's lemma avoids any common continuity assumption.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace Kpz.Profile.Cut.Angle


open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K ε : ℝ} {H : Ω → ℝ → ℝ}

lemma chord_local {x y : ℝ} (hε : 0 < ε) (h : |y-x| ≤ ε) (h' : |y-x| ≤ 1) :
    (y-x)^2 ≤ (1+ε)^2 * ‖unit y - unit x‖^2 := by
  rw [← mul_pow,← sq_abs (y-x)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [← chord]
  rcases le_total |y-x| ‖unit (y-x)-1‖ with hu|hu
  · exact hu.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
  have hd := defect_small h'
  have hs := Complex.abs_im_le_norm (unit (y-x) - 1)
  rw [Complex.sub_im,unit_im,Complex.one_im,sub_zero] at hs
  unfold defect at hd
  linarith [abs_sub_abs_le_abs_sub (y-x) (Real.sin (y-x)),
    mul_le_mul_of_nonneg_right (hu.trans h) (norm_nonneg (unit (y-x) - 1))]

def polygon (f : ℝ → ℝ) (n j : ℕ) :=
  ‖unit (f (mesh 1 n (j+1))) - unit (f (mesh 1 n j))‖^2

lemma polygon_eventually {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (f 1 - f 0)^2 ≤
      (((n:ℝ)+1)*(1+ε)^2) * ∑ j ∈ Finset.range (n+1), polygon f n j := by
  have hf' := hf.div_const ε
  filter_upwards [small_steps zero_lt_one hf,small_steps zero_lt_one hf'] with n hn hn'
  let g := fun j => f (mesh 1 n (j+1)) - f (mesh 1 n j)
  have he : (∑ j ∈ Finset.range (n+1), g j) = f 1 - f 0 := by
    rw [Finset.sum_range_sub (fun j => f (mesh 1 n j)),mesh_last,mesh_zero]
  rw [← he]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [Finset.card_range,Nat.cast_succ,mul_assoc ((n:ℝ)+1),Finset.mul_sum _ _ ((1+ε)^2)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity : 0 ≤ (n:ℝ)+1)
  have h := hn' j hj
  rw [← sub_div,abs_div,abs_of_pos hε,div_le_iff₀ hε,one_mul] at h
  exact chord_local hε h (hn j hj)

theorem polygon_bound (hε : 0 < ε) (hm : Measurable fun ω => H ω 1 - H ω 0)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (H ω) (Icc 0 1))
    (hi : ∀ n j, j ∈ Finset.range (n+1) →
      Integrable (fun ω => polygon (H ω) n j) μ ∧
      (∫ ω, polygon (H ω) n j ∂μ) ≤ K / ((n:ℝ)+1)^2) :
    Integrable (fun ω => (H ω 1 - H ω 0)^2) μ ∧
      ∫ ω, (H ω 1 - H ω 0)^2 ∂μ ≤ (1+ε)^2 * K := by
  let f : ℕ → Ω → ℝ := fun n ω => (((n:ℝ)+1)*(1+ε)^2) *
    ∑ j ∈ Finset.range (n+1), polygon (H ω) n j
  refine integral_bound (f := f) (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun _ => sq_nonneg _) ?_ ?_
    (hc.mono fun ω h => polygon_eventually h hε) ?_
  · intro n
    exact (integrable_finsetSum _ fun j hj => (hi n j hj).1).const_mul _
  · intro n
    exact .of_forall fun ω => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro n
  unfold f
  rw [integral_const_mul,integral_finsetSum _ (fun j hj => (hi n j hj).1)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => (hi n j hj).2)
    (by positivity)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
  field_simp

theorem polygon_lift (hm : Measurable fun ω => H ω 1 - H ω 0)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (H ω) (Icc 0 1))
    (hi : ∀ n j, j ∈ Finset.range (n+1) →
      Integrable (fun ω => polygon (H ω) n j) μ ∧
      (∫ ω, polygon (H ω) n j ∂μ) ≤ K / ((n:ℝ)+1)^2) :
    Integrable (fun ω => (H ω 1 - H ω 0)^2) μ ∧
      ∫ ω, (H ω 1 - H ω 0)^2 ∂μ ≤ K := by
  refine ⟨(polygon_bound zero_lt_one hm hc hi).1,?_⟩
  have ht : Tendsto (fun ε : ℝ => (1+ε)^2 * K) (𝓝[>] 0) (𝓝 K) := by
    simpa using ((show Continuous (fun ε : ℝ => (1+ε)^2 * K) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (polygon_bound (show 0 < ε from hε) hm hc hi).2

end Kpz.Profile.Cut.Angle

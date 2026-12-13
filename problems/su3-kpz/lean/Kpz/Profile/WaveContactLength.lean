module

public import Kpz.Profile.WaveAngleLift

/-!
# A square moment for a continuous argument

On a sufficiently fine mesh the chord determines each increment
of the continuous argument up to a fixed factor. Weighted
Cauchy–Schwarz bounds the angle at the last point by a sum of
squared chords. Fatou's lemma lets the mesh depend on the path.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Finset
open scoped Topology

namespace Kpz.Profile.Cut.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K T b : ℝ} {H : Ω → ℝ → ℝ}


lemma angle_small {x : ℝ} (hx : |x| ≤ 1/2) :
    x^2 ≤ 9/8 * ‖unit x-1‖^2 := by
  have h := Complex.abs_im_le_norm (unit x-1)
  rw [Complex.sub_im,unit_im,Complex.one_im,sub_zero] at h
  have ht : |x|^3 ≤ |x|/4 := by
    nlinarith [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg x) hx 2) (abs_nonneg x)]
  have hs : 23/24 * |x| ≤ ‖unit x-1‖ :=
    by linarith [Real.abs_sub_sin_le x,abs_sub_abs_le_abs_sub x (Real.sin x)]
  have hh := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow,sq_abs] at hh
  nlinarith [sq_nonneg x]

lemma mesh_step (T : ℝ) (n j : ℕ) :
    mesh T n (j+1) - mesh T n j = T/((n:ℝ)+1) := by
  rw [mesh,mesh,Nat.cast_succ]
  ring

lemma short_mesh {δ : ℝ} (hδ : 0 < δ) (T : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j, mesh T n (j+1) - mesh T n j ≤ δ := by
  have hd : Tendsto (fun n : ℕ => T / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ =>
      show (n:ℝ) ≤ (n:ℝ)+1 by linarith) tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.eventually (gt_mem_nhds hδ))
  exact ⟨N,fun n hn j => (mesh_step T n j).le.trans (hN n hn).le⟩

def weightedPolygon (H p : ℝ → ℝ) (T : ℝ) (n : ℕ) :=
  ∑ j ∈ range (n+1), ‖unit (H (mesh T n (j+1))) - unit (H (mesh T n j))‖^2 /
    (p (mesh T n (j+1))-p (mesh T n j))

variable {p : ℝ → ℝ}

lemma weightedPolygon_lower {f : ℝ → ℝ} (hT : 0 < T)
    (hc : ContinuousOn f (Icc 0 T)) (hf : f 0 = 0) (hp : StrictMonoOn p (Icc 0 T)) :
    ∀ᶠ n : ℕ in atTop, f T^2 ≤ 9/8 * weightedPolygon f p T n * (p T-p 0) := by
  have hp' := sub_pos.mpr (hp (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT)
  have hd : ContinuousOn (fun t => 2*f t) (Icc 0 T) := continuousOn_const.mul hc
  filter_upwards [small_steps hT hd] with n hn
  let x := mesh T n
  have hb (j : ℕ) (hj : j ∈ range (n+1)) :
      0 < p (x (j+1))-p (x j) := by
    have hk := mem_range.mp hj
    exact sub_pos.mpr (hp (mesh_mem hT hk.le) (mesh_mem hT hk) (mesh_order hT hj).2.1)
  have hs := sq_sum_div_le_sum_sq_div (range (n+1)) (fun j => f (x (j+1))-f (x j)) hb
  rw [sum_range_sub (fun j => f (x j)),sum_range_sub (fun j => p (x j))] at hs
  simp only [x,mesh_zero,mesh_last,hf,sub_zero] at hs
  apply (div_le_iff₀ hp').mp
  refine hs.trans ?_
  unfold weightedPolygon
  rw [Finset.mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← chord,← mul_div_assoc]
  refine div_le_div_of_nonneg_right (angle_small ?_) (hb j hj).le
  have h := hn j hj
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith

variable {δ : ℝ}

def ChordBound (μ : Measure Ω) (H : Ω → ℝ → ℝ) (B x y : ℝ) : Prop :=
  Integrable (fun w => ‖unit (H w y)-unit (H w x)‖^2) μ ∧
    ∫ w, ‖unit (H w y)-unit (H w x)‖^2 ∂μ ≤ B

lemma weightedPolygon_bound (hT : 0 < T) (hp : StrictMonoOn p (Icc 0 T))
    (hb : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ T → y-x ≤ δ →
      ChordBound μ H (K*(p y-p x)^2) x y)
    (n : ℕ) (hs : ∀ j, mesh T n (j+1) - mesh T n j ≤ δ) :
    Integrable (fun w => weightedPolygon (H w) p T n) μ ∧
      ∫ w, weightedPolygon (H w) p T n ∂μ ≤ K*(p T-p 0) := by
  let x := mesh T n
  let c (j : ℕ) (w : Ω) := ‖unit (H w (x (j+1))) - unit (H w (x j))‖^2 /
      (p (x (j+1))-p (x j))
  have hc (j : ℕ) (hj : j ∈ range (n+1)) :
      Integrable (c j) μ ∧ ∫ w, c j w ∂μ ≤ K*(p (x (j+1))-p (x j)) := by
    have hk := mem_range.mp hj
    obtain ⟨ha,ha',ha''⟩ := mesh_order hT hj
    obtain ⟨hi,hI⟩ := hb _ _ ha ha' ha'' (hs j)
    have hx : 0 < p (x (j+1))-p (x j) :=
      sub_pos.mpr (hp (mesh_mem hT hk.le) (mesh_mem hT hk) ha')
    refine ⟨hi.div_const _,?_⟩
    unfold c
    rw [integral_div]
    refine (div_le_div_of_nonneg_right hI hx.le).trans_eq ?_
    change K*(p (x (j+1))-p (x j))^2/(p (x (j+1))-p (x j)) = _
    field_simp
  have hi := fun j hj => (hc j hj).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  change ∫ w, ∑ j ∈ range (n+1), c j w ∂μ ≤ _
  rw [integral_finsetSum _ hi]
  refine (sum_le_sum fun j hj => (hc j hj).2).trans_eq ?_
  rw [← Finset.mul_sum,sum_range_sub (fun j => p (x j))]
  simp [x]

theorem angle_square (hT : 0 ≤ T) (hδ : 0 < δ)
    (hm : Measurable (fun w => H w T)) (hc : ∀ w, ContinuousOn (H w) (Icc 0 T))
    (h0 : ∀ w, H w 0 = 0) (hp : StrictMonoOn p (Icc 0 T))
    (hb : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ T → y-x ≤ δ →
      ChordBound μ H (K*(p y-p x)^2) x y) :
    Integrable (fun w => H w T^2) μ ∧
      ∫ w, H w T^2 ∂μ ≤ 9/8*K*(p T-p 0)^2 := by
  rcases hT.eq_or_lt with he|he
  · subst T
    simp [h0]
  have hp' : 0 < p T-p 0 := sub_pos.mpr (hp (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) he)
  obtain ⟨N,hN⟩ := short_mesh hδ T
  let f := fun n (w : Ω) => 9/8*weightedPolygon (H w) p T (n+N)*(p T-p 0)
  have hf (n : ℕ) := weightedPolygon_bound he hp hb (n+N) (hN _ (Nat.le_add_left _ _))
  refine integral_bound (f := f) (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun _ => sq_nonneg _) (fun n => (((hf n).1).const_mul _).mul_const _)
    (fun n => .of_forall fun w => ?_) (.of_forall fun w => ?_) (fun n => ?_)
  · apply mul_nonneg _ hp'.le
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j hj => ?_)
    have hk := mem_range.mp hj
    exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr
      (hp (mesh_mem he hk.le) (mesh_mem he hk) (mesh_order he hj).2.1).le)
  · obtain ⟨M,hM⟩ := eventually_atTop.mp (weightedPolygon_lower he (hc w) (h0 w) hp)
    exact eventually_atTop.mpr ⟨M,fun n hn => hM _ (hn.trans (Nat.le_add_right _ _))⟩
  · unfold f
    rw [integral_mul_const,integral_const_mul]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hf n).2 (by norm_num : (0:ℝ) ≤ 9/8)) hp'.le).trans_eq
        (by ring)

end Kpz.Profile.Cut.Angle

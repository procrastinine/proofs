import Kpz.Profile.ScatterOpticalTest

/-!
# Continuity of test integrals in the moment transform

We compare two positive measures through their transforms against
the second-moment kernel. The measures may have infinite total mass.
A bound on the transform for time arguments in the unit interval
controls all compact intervals in the frequency variable.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.Optical
open Kpz.Transport Kpz.ZeroMomentum

structure TransformBound (μ : Measure ℝ) (B : ℝ) : Prop where
  symmetric : μ.map (fun x => -x) = μ
  integrable : ∀ t, Integrable (kernT t) μ
  bound : ∀ t, |t| ≤ 1 → (∫ x, kernT t x ∂μ) ≤ B

def TransformError (μ ν : Measure ℝ) (E : ℝ) : Prop :=
  ∀ t, |(∫ x, kernT t x ∂μ) - ∫ x, kernT t x ∂ν| ≤ E*(1+t^2)

variable {μ ν : Measure ℝ} {B D E : ℝ} {f : ℝ → ℝ}

lemma TransformError.mono (he : TransformError μ ν D) (h : D ≤ E) :
    TransformError μ ν E :=
  fun t => (he t).trans (mul_le_mul_of_nonneg_right h (by positivity))

lemma TransformError.trans {ρ : Measure ℝ} (he : TransformError μ ν D)
    (he' : TransformError ν ρ E) : TransformError μ ρ (D+E) := by
  intro t
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (he t) (he' t))

lemma TransformBound.integral (hμ : TransformBound μ B) (hf : Continuous f)
    (hk : HasCompactSupport f) : Integrable f μ := by
  obtain ⟨R,F,hR,_,hs,hF⟩ := compact_data hf hk
  have hr : |R⁻¹| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hR
  exact local_integrable hf hs hF
    (measure_bound (by linarith) (hμ.integrable _) (hμ.bound _ hr)).1

private theorem compare_modulus (hf : Continuous f) (hk : HasCompactSupport f)
    (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ ν : Measure ℝ} {r b : ℝ},
      TransformBound μ B → TransformBound ν B → 0 < r → r ≤ 1 → 0 ≤ b →
      (∀ x y, |x-y| ≤ r → |f y-f x| ≤ b) → TransformError μ ν (D*r^20) →
      |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ C*(b+r) := by
  obtain ⟨R,F,hR,hF,hs,hf'⟩ := compact_data hf hk
  have hi := hf.integrable_of_hasCompactSupport (μ := volume) hk
  let A := 4*R^2*B
  let H := (∫ y, |f y|)*tentConstant*(2*B+3*D)
  have hT := tentConstant_pos
  have hA : 0 ≤ A := by unfold A; positivity
  have hH : 0 ≤ H := by
    have hl : 0 ≤ ∫ y, |f y| := integral_nonneg fun _ => abs_nonneg _
    unfold H
    positivity
  refine ⟨A+(A*(R^2*F)+H)+1,by positivity,?_⟩
  intro μ ν r b hμ hν hr hr' hb hm he
  have hc := compare hf hi hR hs hf' hr hr' hF.le hb hm hμ.symmetric hν.symmetric
    hμ.integrable hν.integrable hB hD hμ.bound hν.bound he
  refine hc.trans ?_
  change A*(b+r^2*R^2*F)+H*r ≤ _
  have ht : A*(R^2*F) ≥ 0 := by positivity
  have hu := mul_le_mul_of_nonneg_left (show r^2 ≤ r by nlinarith) ht
  linarith [mul_nonneg hA hr.le,mul_nonneg ht hb,mul_nonneg hH hb]

theorem test_rate (hf : Continuous f) (hk : HasCompactSupport f)
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ x y, |f x-f y| ≤ L*|x-y|)
    (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ ν : Measure ℝ} {r : ℝ},
      TransformBound μ B → TransformBound ν B → 0 < r → r ≤ 1 →
      TransformError μ ν (D*r^20) → |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ C*r := by
  obtain ⟨C,hC,hc⟩ := compare_modulus hf hk hB hD
  refine ⟨C*(L+1),by positivity,?_⟩
  intro μ ν r hμ hν hr hr' he
  rw [mul_assoc,add_mul,one_mul]
  refine hc hμ hν hr hr' (by positivity) ?_ he
  intro x y hxy
  rw [abs_sub_comm]
  exact (hl x y).trans (mul_le_mul_of_nonneg_left hxy hL)

theorem compare_tendsto {ι : Type*} {l : Filter ι} {μ ν : ι → Measure ℝ}
    (hf : Continuous f) (hk : HasCompactSupport f) (hB : 0 ≤ B)
    (hμ : ∀ᶠ i in l, TransformBound (μ i) B)
    (hν : ∀ᶠ i in l, TransformBound (ν i) B)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, TransformError (μ i) (ν i) ε) :
    Tendsto (fun i => (∫ x, f x ∂μ i) - ∫ x, f x ∂ν i) l (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := compare_modulus hf hk hB zero_le_one
  obtain ⟨R,_,_,_,hs,_⟩ := compact_data hf hk
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let b := ε / (4*C)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp (compact_uniform hf hs) b hb
  let r := min b (min 1 (δ/2))
  have hr : 0 < r := by unfold r; positivity
  have hb' : r ≤ b := min_le_left _ _
  have hr' : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrδ : r < δ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
    (by linarith : δ/2 < δ)
  filter_upwards [hμ,hν,he (1*r^20) (by positivity)] with i hi hj he'
  rw [Real.dist_eq,sub_zero]
  refine (hc hi hj hr hr' hb.le ?_ he').trans_lt ?_
  · intro x y hxy
    rw [abs_sub_comm,←Real.dist_eq]
    exact (show dist (f x) (f y) < b from hd (by rw [Real.dist_eq]; exact hxy.trans_lt hrδ)).le
  have hu : 4*C*b = ε := by unfold b; field_simp
  linarith [mul_le_mul_of_nonneg_left hb' hC.le]


lemma TransformBound.mono (hμ : TransformBound μ B) (h : B ≤ D) : TransformBound μ D :=
  ⟨hμ.symmetric,hμ.integrable,fun t ht => (hμ.bound t ht).trans h⟩

lemma TransformBound.transfer (hν : TransformBound ν B) (hD : 0 ≤ D)
    (hμ : μ.map (fun x => -x) = μ) (hi : ∀ t, Integrable (kernT t) μ)
    (he : TransformError μ ν D) : TransformBound μ (B+2*D) := by
  refine ⟨hμ,hi,fun t ht => ?_⟩
  have hs : t^2 ≤ 1 := by rw [←sq_abs]; exact pow_le_one₀ (abs_nonneg _) ht
  linarith [(abs_le.mp (he t)).2,hν.bound t ht,mul_le_of_le_one_right hD hs]

theorem smooth_lipschitz (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y, |f x-f y| ≤ L*|x-y| := by
  obtain ⟨_,L,_,hL,_,hl⟩ := compact_data (hf.continuous_deriv le_rfl) hk.deriv
  refine ⟨L,hL,fun x y => ?_⟩
  rw [←Real.norm_eq_abs,←Real.norm_eq_abs (x-y)]
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hl x) (mem_univ y) (mem_univ x)

theorem test_power (hf : Continuous f) (hk : HasCompactSupport f)
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ x y, |f x-f y| ≤ L*|x-y|)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ ν : Measure ℝ} {v : ℝ},
      TransformBound μ B → TransformBound ν B → 0 < v → v ≤ 1 →
      TransformError μ ν (D*v^δ) →
      |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ C*v^(δ/20) := by
  obtain ⟨C,hC,hc⟩ := test_rate hf hk hL hl hB hD
  refine ⟨C,hC,?_⟩
  intro μ ν v hμ hν hv hv' he
  apply hc hμ hν (by positivity) (Real.rpow_le_one hv.le hv' (by positivity))
  rw [←Real.rpow_mul_natCast hv.le,show δ/20*((20:ℕ):ℝ) = δ by push_cast; ring]
  exact he

end Kpz.Profile.Optical

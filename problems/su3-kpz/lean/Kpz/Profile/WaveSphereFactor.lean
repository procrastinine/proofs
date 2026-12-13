module

public import Kpz.Profile.WaveSphereLink
public import Mathlib.Analysis.Complex.MeanValue

/-!
# A quantitative estimate for normalized factors

Suppose that two holomorphic functions on disks agree up to a small
jump on a pair of reciprocal circles. Cauchy averaging separates the
two functions. The exterior term contributes only its central value.
Subtracting the same identity at the normalization point bounds the
variation of the interior function by the size of the jump.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.Sphere

open Metric

variable {r ρ σ δ : ℝ} {q z : ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Two points on reciprocal circles in the respective spectral disks. -/
def reciprocal (ρ : ℝ) (q z : ℂ) := q*z = q+z ∧ ‖q-1‖ = ρ ∧ ‖z-1‖ = ρ⁻¹

def Hol (r : ℝ) (F : ℂ → E) := ∀ q ∈ disk r, DifferentiableAt ℂ F q

variable {F H : ℂ → E}

lemma Hol.continuousOn (h : Hol r F) : ContinuousOn F (disk r) :=
  fun _ hq => (h _ hq).continuousAt.continuousWithinAt

private lemma unit_image (hb : 0 ≤ ρ) (hr : ρ < r) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    1 + (ρ : ℂ)*w ∈ disk r := by
  rw [mem_disk,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hb]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hb hw) hr

private lemma hol_unit (hb : 0 ≤ ρ) (hr : ρ < r) (hF : Hol r F) :
    DiffContOnCl ℂ (fun w : ℂ => F (1+(ρ:ℂ)*w)) (ball 0 |(1:ℝ)|) := by
  rw [abs_one]
  refine DifferentiableOn.diffContOnCl fun w hw => ?_
  have hw' := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hw)
  exact ((hF _ (unit_image hb hr hw')).comp w
    (show DifferentiableAt ℂ (fun x : ℂ => 1+(ρ:ℂ)*x) w by fun_prop)).differentiableWithinAt

private lemma outer_radius (h : 1 < ρ) (hr : ρ < r) : ρ⁻¹ < r :=
  (inv_lt_one_of_one_lt₀ h).trans (h.trans hr)

private lemma circle_nonzero {w : ℂ} (hw : w ∈ sphere 0 (1:ℝ)) : w ≠ 0 :=
  norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hw).trans_ne one_ne_zero)

private lemma reciprocal_param (hρ : 0 < ρ) {w : ℂ} (hw : w ∈ sphere 0 (1:ℝ)) :
    reciprocal ρ (1+(ρ:ℂ)*w) (1+((ρ⁻¹:ℝ):ℂ)*w⁻¹) := by
  have hw' := circle_nonzero hw
  have hn : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  refine ⟨?_,?_,?_⟩
  · rw [Complex.ofReal_inv]
    field_simp
    ring
  · rw [add_sub_cancel_left,norm_mul,mem_sphere_zero_iff_norm.mp hw,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
  rw [add_sub_cancel_left,norm_mul,norm_inv,mem_sphere_zero_iff_norm.mp hw,
    inv_one,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ)]

private lemma weight_ne {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - a*w ≠ 0 := by
  have hl : ‖a*w‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hw) ha
  exact sub_ne_zero.mpr (fun he => by rw [← he,norm_one] at hl; exact lt_irrefl _ hl)

variable [CompleteSpace E]

private lemma outer_mean (h : 1 < ρ) (hr : ρ < r) (hH : Hol r H)
    {a : ℂ} (ha : ‖a‖ < 1) :
    circleAverage (fun w : ℂ => (w/(w-a)) • H (1+((ρ⁻¹:ℝ):ℂ)*w⁻¹)) 0 1 = H 1 := by
  let g := fun w : ℂ => (1-a*w)⁻¹ • H (1+((ρ⁻¹:ℝ):ℂ)*w)
  have hg : DiffContOnCl ℂ g (ball 0 |(1:ℝ)|) := by
    rw [abs_one]
    refine DifferentiableOn.diffContOnCl fun w hw => ?_
    have hw' := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hw)
    have hd : DifferentiableAt ℂ (fun x : ℂ => 1-a*x) w := by fun_prop
    exact ((hd.inv (weight_ne ha hw')).smul
      ((hH _ (unit_image (inv_nonneg.mpr (by linarith)) (outer_radius h hr) hw')).comp w
        (show DifferentiableAt ℂ (fun x : ℂ => 1+((ρ⁻¹:ℝ):ℂ)*x) w by
          fun_prop))).differentiableWithinAt
  have hx := hg.circleAverage
  rw [← circleAverage_zero_one_congr_inv] at hx
  rw [← show g 0 = H 1 by simp [g], ← hx]
  apply circleAverage_congr_sphere
  intro w hw
  rw [abs_one] at hw
  dsimp only [g]
  rw [show 1-a*w⁻¹ = (w-a)/w by rw [sub_div,div_self (circle_nonzero hw),div_eq_mul_inv],
    inv_div]

/-- Cauchy separation of an approximate pair. Only the outer jump enters. -/
theorem cauchy_separate (hσ : 1 ≤ σ) (hρ : σ < ρ) (hr : ρ < r)
    (hF : Hol r F) (hH : Hol r H)
    (hjump : ∀ q z : ℂ, reciprocal ρ q z → ‖F q-H z‖ ≤ δ)
    (hq : ‖q-1‖ ≤ σ) :
    ‖F q - H 1‖ ≤ ρ / (ρ-σ) * δ := by
  have hp : 0 < ρ := by linarith
  have hp' := hσ.trans_lt hρ
  have hs := sub_pos.mpr hρ
  let a := (q-1)/(ρ:ℂ)
  let f := fun w : ℂ => w/(w-a)
  let U := fun w : ℂ => F (1+(ρ:ℂ)*w)
  let V := fun w : ℂ => H (1+((ρ⁻¹:ℝ):ℂ)*w⁻¹)
  have ha : ‖a‖ ≤ σ/ρ := by
    rw [show a = (q-1)/(ρ:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp]
    exact div_le_div_of_nonneg_right hq hp.le
  have ha' : ‖a‖ < 1 := ha.trans_lt ((div_lt_one hp).mpr hρ)
  have hc : ∀ w ∈ sphere (0:ℂ) 1, ContinuousAt f w := by
    intro w hw
    have hn : w-a ≠ 0 := sub_ne_zero.mpr fun hwa => by
      rw [← hwa,mem_sphere_zero_iff_norm.mp hw] at ha'
      exact lt_irrefl _ ha'
    unfold f
    fun_prop
  have hU : ContinuousOn (fun w => f w • U w) (sphere 0 1) := by
    intro w hw
    have hu : ContinuousAt U w :=
      (hF _ (unit_image hp.le hr (mem_sphere_zero_iff_norm.mp hw).le)).continuousAt.comp
        (f := fun w : ℂ => 1+(ρ:ℂ)*w)
        (show ContinuousAt (fun w : ℂ => 1+(ρ:ℂ)*w) w by fun_prop)
    exact ((hc w hw).smul hu).continuousWithinAt
  have hV : ContinuousOn (fun w => f w • V w) (sphere 0 1) := by
    intro w hw
    have hn := circle_nonzero hw
    have hv : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv,mem_sphere_zero_iff_norm.mp hw,inv_one]
    have hc' : ContinuousAt V w :=
      (hH _ (unit_image (inv_nonneg.mpr hp.le) (outer_radius hp' hr) hv)).continuousAt.comp
        (f := fun w : ℂ => 1+((ρ⁻¹:ℝ):ℂ)*w⁻¹)
        (show ContinuousAt (fun w : ℂ => 1+((ρ⁻¹:ℝ):ℂ)*w⁻¹) w by fun_prop)
    exact ((hc w hw).smul hc').continuousWithinAt
  have hh : circleAverage (fun w => f w • U w) 0 1 = F q := by
    have he := (hol_unit hp.le hr hF).circleAverage_smul_div
      (show a ∈ ball 0 |(1:ℝ)| by rwa [abs_one,mem_ball_zero_iff])
    have hn : (ρ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have he' : 1+(ρ:ℂ)*a = q := by unfold a; field_simp; ring
    simpa only [sub_zero,he'] using he
  have hh' : circleAverage (fun w => f w • V w) 0 1 = H 1 := outer_mean hp' hr hH ha'
  rw [← hh,← hh',← circleAverage_fun_sub
    (hU.circleIntegrable zero_le_one) (hV.circleIntegrable zero_le_one)]
  refine norm_circleAverage_le_circleAverage_norm.trans
    (circleAverage_mono_on_of_le_circle ((hU.sub hV).norm.circleIntegrable zero_le_one) ?_)
  intro w hw
  rw [abs_one] at hw
  have hb : ‖f w‖ ≤ ρ/(ρ-σ) := by
    unfold f
    rw [norm_div,mem_sphere_zero_iff_norm.mp hw]
    have hw' := norm_sub_norm_le w a
    rw [mem_sphere_zero_iff_norm.mp hw] at hw'
    apply (div_le_div_iff₀ (show 0 < ‖w-a‖ by linarith) hs).mpr
    have hm := (le_div_iff₀ hp).mp ha
    nlinarith
  change ‖f w • U w - f w • V w‖ ≤ _
  rw [← smul_sub,norm_smul]
  exact mul_le_mul hb (hjump _ _ (reciprocal_param hp hw)) (norm_nonneg _)
    (div_nonneg hp.le hs.le)

/-- The normalization fixes the constant left undetermined by the jump. -/
theorem cauchy_variation (hσ : 1 ≤ σ) (hρ : σ < ρ) (hr : ρ < r)
    (hF : Hol r F) (hH : Hol r H)
    (hjump : ∀ q z : ℂ, reciprocal ρ q z → ‖F q-H z‖ ≤ δ)
    (hq : ‖q-1‖ ≤ σ) :
    ‖F q - F 0‖ ≤ 2 * (ρ / (ρ-σ)) * δ := by
  have he := cauchy_separate hσ hρ hr hF hH hjump hq
  have he' := cauchy_separate hσ hρ hr hF hH hjump
    (show ‖(0:ℂ)-1‖ ≤ σ by simpa using hσ)
  rw [norm_sub_rev] at he'
  exact (norm_sub_le_norm_sub_add_norm_sub (F q) (H 1) (F 0)).trans (by linarith)

lemma reciprocal.left (h : reciprocal ρ q z) (hr : ρ < r) : q ∈ disk r := by
  rwa [mem_disk,h.2.1]

lemma reciprocal.right (h : reciprocal ρ q z) (hρ : 1 < ρ) (hr : ρ < r) : z ∈ disk r := by
  rw [mem_disk,h.2.2]
  exact outer_radius hρ hr

/-- Gluing on a full overlap forces the interior function to be constant. -/
theorem constant_of_glue (hr : 1 < r) (hF : Hol r F) (hH : Hol r H)
    (h : ∀ q z, q ∈ disk r → z ∈ disk r → q*z = q+z → F q = H z)
    (hq : q ∈ disk r) : F q = F 0 := by
  let σ := max 1 ‖q-1‖
  have hσ : 1 ≤ σ := le_max_left _ _
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (show σ < r from max_lt hr (mem_disk.mp hq))
  have hj : ∀ x z, reciprocal ρ x z → ‖F x-H z‖ ≤ 0 := by
    intro x z hz
    rw [h _ _ (hz.left hρ') (hz.right (hσ.trans_lt hρ) hρ') hz.1,sub_self,norm_zero]
  have he := cauchy_variation hσ hρ hρ' hF hH hj (le_max_right 1 ‖q-1‖)
  rw [mul_zero,norm_le_zero_iff,sub_eq_zero] at he
  exact he

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {U V : ℂ → Mat ι}

private lemma pair_bound (hσ : 1 ≤ σ) (hρ : σ < ρ) (hr : ρ < r)
    (hU : Hol r U) (hV : Hol r V) (hU0 : U 0 = 1) (hV0 : V 0 = 1)
    (hd : 0 ≤ δ) (hδ : 4 * (ρ / (ρ-σ)) * δ ≤ 1)
    (h₁ : ∀ q z : ℂ, reciprocal ρ q z → ‖U q-V z‖ ≤ δ * ‖V z‖)
    (h₂ : ∀ q z : ℂ, reciprocal ρ q z → ‖V q-U z‖ ≤ δ * ‖U z‖) :
    ∀ q : ℂ, ‖q-1‖ ≤ σ → max ‖U q‖ ‖V q‖ ≤ 2 := by
  let N := fun q => max ‖U q‖ ‖V q‖
  have hsub : closedBall (1:ℂ) σ ⊆ disk r := closedBall_subset_ball (hρ.trans hr)
  have hc : ContinuousOn N (closedBall (1:ℂ) σ) :=
    ((hU.continuousOn.mono hsub).norm).sup ((hV.continuousOn.mono hsub).norm)
  obtain ⟨b,hb,hm⟩ := (isCompact_closedBall (1:ℂ) σ).exists_isMaxOn
    ⟨1,mem_closedBall_self (by linarith)⟩ hc
  have hbm : ‖b-1‖ ≤ σ := by rwa [mem_closedBall,dist_eq_norm] at hb
  have hb' : 0 ≤ N b := (norm_nonneg _).trans (le_max_left _ _)
  have hN : ∀ q z, reciprocal ρ q z → N z ≤ N b := by
    intro q z hz
    apply hm
    rw [mem_closedBall,dist_eq_norm,hz.2.2]
    exact (inv_lt_one_of_one_lt₀ (hσ.trans_lt hρ)).le.trans hσ
  have hv : ‖U b-U 0‖ ≤ 2 * (ρ / (ρ-σ)) * (δ * N b) :=
    cauchy_variation hσ hρ hr hU hV (fun q z hz => (h₁ _ _ hz).trans
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (hN q z hz)) hd)) hbm
  have hu : ‖V b-V 0‖ ≤ 2 * (ρ / (ρ-σ)) * (δ * N b) :=
    cauchy_variation hσ hρ hr hV hU (fun q z hz => (h₂ _ _ hz).trans
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (hN q z hz)) hd)) hbm
  rw [hU0] at hv
  rw [hV0] at hu
  have hn : N b ≤ 1 + 2 * (ρ / (ρ-σ)) * (δ * N b) := by
    have hx := norm_sub_norm_le (U b) 1
    have hy := norm_sub_norm_le (V b) 1
    rw [norm_one] at hx hy
    exact max_le (by linarith) (by linarith)
  have hfin : N b ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_right hδ hb']
  intro q hq
  exact (hm (show q ∈ closedBall (1:ℂ) σ by rwa [mem_closedBall,dist_eq_norm])).trans hfin

/-- Quantitative normalized splitting for two reciprocal relative errors. -/
theorem split_bound (hσ : 1 ≤ σ) (hρ : σ < ρ) (hr : ρ < r)
    (hU : Hol r U) (hV : Hol r V) (hU0 : U 0 = 1) (hV0 : V 0 = 1)
    (hd : 0 ≤ δ) (hδ : 4 * (ρ / (ρ-σ)) * δ ≤ 1)
    (h₁ : ∀ q z : ℂ, reciprocal ρ q z → ‖U q-V z‖ ≤ δ * ‖V z‖)
    (h₂ : ∀ q z : ℂ, reciprocal ρ q z → ‖V q-U z‖ ≤ δ * ‖U z‖)
    (hq : ‖q-1‖ ≤ σ) :
    ‖U q-1‖ ≤ 4 * (ρ / (ρ-σ)) * δ ∧ ‖V q-1‖ ≤ 4 * (ρ / (ρ-σ)) * δ := by
  have hb := pair_bound hσ hρ hr hU hV hU0 hV0 hd hδ h₁ h₂
  have hz : ∀ x z, reciprocal ρ x z → ‖z-1‖ ≤ σ := fun _ _ h => by
    rw [h.2.2]
    exact (inv_lt_one_of_one_lt₀ (hσ.trans_lt hρ)).le.trans hσ
  have he : 4 * (ρ / (ρ-σ)) * δ = 2 * (ρ / (ρ-σ)) * (δ * 2) := by ring
  rw [he]
  constructor
  · rw [← hU0]
    exact cauchy_variation hσ hρ hr hU hV (fun x z h => (h₁ _ _ h).trans
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (hb z (hz _ _ h))) hd)) hq
  rw [← hV0]
  exact cauchy_variation hσ hρ hr hV hU (fun x z h => (h₂ _ _ h).trans
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (hb z (hz _ _ h))) hd)) hq

end

end Kpz.Profile.Sphere

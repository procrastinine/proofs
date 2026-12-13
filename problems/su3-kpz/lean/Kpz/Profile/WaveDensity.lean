import Kpz.Profile.ScatterSamplingLaw
import Kpz.Profile.ScatterUniformCells
import Kpz.Profile.ScatterRowSum

/-!
# The signed row densities

With counting measure on height and width and Lebesgue measure on
rapidity, the two Green coefficients become ordinary integrable
densities. A rescaled Cauchy kernel controls both their moments and
the contribution above the rapidity cutoff.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Scatter Scatter.Cell

variable {C : Cutoff} {B M U : ℝ}


def rowMeasure (d : ℕ) : Measure (RowIndex d × ℝ) := Measure.count.prod volume

instance (d : ℕ) : SigmaFinite (rowMeasure d) := by
  unfold rowMeasure
  infer_instance

def density (C : Cutoff) (j : Fin 2) (M : ℝ) (z : RowIndex d × ℝ) : ℝ :=
  widthWeight C d (z.1.1.val+1) j M ((z.1.2:ℝ)+1) z.2

private lemma measurable_fix {f : ℝ → ℝ → ℝ}
    (h : Measurable (fun p : ℝ × ℝ => f p.1 p.2)) (s : ℝ) : Measurable (f s) :=
  h.comp measurable_prodMk_left

omit [NeZero d] in
lemma measurable_density (C : Cutoff) (j : Fin 2) (M : ℝ) :
    Measurable (density (d := d) C j M) := by
  apply measurable_from_prod_countable_right
  intro i
  exact measurable_fix (f := widthWeight C d (i.1.val+1) j M)
    (measurable_widthWeight C d (i.1.val+1) j M) ((i.2:ℝ)+1)

omit [NeZero d] in
lemma density_support {z : RowIndex d × ℝ} {j : Fin 2} (hm : 4 ≤ M)
    (h : density C j M z ≠ 0) : (z.1.2:ℝ)+1 ∈ Icc (M-1) (2*M+1) := by
  by_contra hs
  exact h (widthWeight_zero C d (z.1.1.val+1) j (positive_scale hm) hs z.2)

omit [NeZero d] in
lemma density_pointwise (hb : UniformBounds C d B) (hm : 4 ≤ M)
    (j : Fin 2) (z : RowIndex d × ℝ) :
    |density C j M z| ≤ 2*B/(M+|z.2|)^(4+j.val) :=
  (hb.bound z.1.1 j).width_bound hm _ _

omit [NeZero d] in
lemma row_integral {g : RowIndex d × ℝ → ℝ} (hi : Integrable g (rowMeasure d)) :
    (∫ z, g z ∂rowMeasure d) = ∑' i, ∫ u, g (i,u) := by
  unfold rowMeasure at hi ⊢
  rw [integral_prod _ hi,integral_countable hi.integral_prod_left]
  simp [Measure.real]

lemma cauchy_kernel (h : 0 < U) :
    Integrable (fun u : ℝ => 1/(U+|u|)^2) ∧
    (∫ u : ℝ, 1/(U+|u|)^2) ≤ π/U := by
  let f (u : ℝ) := (U^2)⁻¹ * (1+(U⁻¹*u)^2)⁻¹
  have hi : Integrable f := (integrable_inv_one_add_mul_sq (inv_ne_zero h.ne')).const_mul _
  have hle (u : ℝ) : 1/(U+|u|)^2 ≤ f u := by
    have he : f u = 1/(U^2+u^2) := by
      dsimp only [f]
      rw [← mul_inv,one_div]
      congr 1
      field_simp
    rw [he]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_nonneg h.le (abs_nonneg u),sq_abs u]
  have hi' : Integrable (fun u : ℝ => 1/(U+|u|)^2) := by
    refine hi.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun u => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/(U+|u|)^2)]
    exact hle u
  refine ⟨hi',(integral_mono hi' hi hle).trans_eq ?_⟩
  rw [show (∫ u, f u) = (U^2)⁻¹ * (π/|U⁻¹|) by
    unfold f
    rw [integral_const_mul,integral_univ_inv_one_add_mul_sq],abs_of_pos (inv_pos.mpr h)]
  field_simp

omit [NeZero d] in
theorem support_bound {f : RowIndex d × ℝ → ℝ} {A : ℝ}
    (hm : 1 ≤ M) (hu : 0 < U) (ha : 0 ≤ A) (hf : Measurable f)
    (hz : ∀ z, (z.1.2:ℝ)+1 ∉ Icc (M-1) (2*M+1) → f z = 0)
    (hb : ∀ z, |f z| ≤ A * (1/(U+|z.2|)^2)) :
    Integrable f (rowMeasure d) ∧
    (∫ z, |f z| ∂rowMeasure d) ≤ 3*d*M*(A*(π/U)) := by
  have hi := (cauchy_kernel hu).1.const_mul A
  have hs (i : RowIndex d) : Integrable (fun u => f (i,u)) := by
    refine hi.mono' (hf.comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall fun u => ?_)
    rw [Real.norm_eq_abs]
    exact hb (i,u)
  have ht := row_sum_le (d := d) (f := fun i => ∫ u, |f (i,u)|)
    hm (by positivity : 0 ≤ A*(π/U)) (fun i h => ?_) (fun i => ?_)
  · have hfi : Integrable f (rowMeasure d) := by
      rw [rowMeasure,integrable_prod_iff hf.aestronglyMeasurable]
      refine ⟨.of_forall hs,integrable_count_iff.mpr ?_⟩
      simpa only [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun u => abs_nonneg (f (_,u))))]
        using ht.1
    exact ⟨hfi,(row_integral hfi.abs).le.trans ht.2⟩
  · simp only [show ∀ u, f (i,u) = 0 from fun u => hz (i,u) h,abs_zero,integral_zero]
  · apply (integral_mono (hs i).abs hi (fun u => hb (i,u))).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (cauchy_kernel hu).2 ha

def densityConstant (d : ℕ) (B : ℝ) := 96*d*B*π

omit [NeZero d] in
lemma densityConstant_nonneg (h : UniformBounds C d B) : 0 ≤ densityConstant d B := by
  have := h.one
  unfold densityConstant
  positivity

omit [NeZero d] in
theorem density_moment (hb : UniformBounds C d B) (hm : 4 ≤ M)
    (j : Fin 2) {p : ℕ} (hp : p ≤ 2) :
    Integrable (fun z => |density C j M z| * (M+|z.2|)^p) (rowMeasure d) ∧
    (∫ z, |density C j M z| * (M+|z.2|)^p ∂rowMeasure d) ≤
      densityConstant d B * M^p / (M^2 * M^j.val) := by
  have hm' := positive_scale hm
  have hB := hb.one
  have hf : Measurable (fun z : RowIndex d × ℝ => |density C j M z| * (M+|z.2|)^p) :=
    (measurable_density _ _ _).abs.mul ((measurable_const.add measurable_snd.abs).pow_const _)
  have h := support_bound (M := M) (by linarith) hm'
    (by positivity : 0 ≤ 2*B*M^p/(M^2*M^j.val)) hf (fun z hz => ?_) (fun z => ?_)
  · refine ⟨h.1,?_⟩
    apply le_trans _ (h.2.trans ?_)
    · exact integral_mono h.1 h.1.abs (fun z => le_abs_self _)
    unfold densityConstant
    field_simp
    nlinarith [show 0 ≤ (d:ℝ)*B*π by positivity]
  · have hz' : density C j M z = 0 := by
      by_contra hn
      exact hz (density_support hm hn)
    rw [hz',abs_zero,zero_mul]
  · let Y := M+|z.2|
    have hY : 0 < Y := by unfold Y; positivity
    have hY' : M ≤ Y := le_add_of_nonneg_right (abs_nonneg _)
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hY.le _))]
    apply (mul_le_mul_of_nonneg_right (density_pointwise hb hm j z)
      (pow_nonneg hY.le _)).trans
    change 2*B/Y^(4+j.val) * Y^p ≤ 2*B*M^p/(M^2*M^j.val) * (1/Y^2)
    have he : 2*B*M^p/(M^2*M^j.val) * (1/Y^2) =
        2*B/M^(2+j.val-p) * (1/Y^2) := by
      rw [pow_sub₀ _ hm'.ne' (by omega),pow_add]
      field_simp
    rw [he]
    calc
      _ = 2*B/Y^(2+j.val-p) * (1/Y^2) := by
        rw [pow_sub₀ _ hY.ne' (by omega),pow_add,pow_add]
        field_simp
      _ ≤ _ := by gcongr

def above (U : ℝ) (z : RowIndex d × ℝ) : Prop := z.2 ∉ Icc (-U) U

omit [NeZero d] in
theorem density_tail (hb : UniformBounds C d B) (hm : 4 ≤ M) (hu : 0 < U) :
    (∫ z in {z | above U z}, |density C 1 M z| * (M+|z.2|) ∂rowMeasure d) ≤
      densityConstant d B * M / U^3 := by
  let E : Set (RowIndex d × ℝ) := {z | above U z}
  let f (z : RowIndex d × ℝ) := |density C 1 M z| * (M+|z.2|)
  have hE : MeasurableSet E := (measurable_snd measurableSet_Icc).compl
  have hf : Measurable f :=
    (measurable_density _ _ _).abs.mul (measurable_const.add measurable_snd.abs)
  have hm' := positive_scale hm
  have hB := hb.one
  have h := support_bound (M := M) (by linarith) hu
    (by positivity : 0 ≤ 32*B/U^2) (hf.indicator hE) (fun z hz => ?_) (fun z => ?_)
  · change (∫ z in E, f z ∂rowMeasure d) ≤ _
    rw [← integral_indicator hE]
    apply (integral_mono h.1 h.1.abs (fun _ => le_abs_self _)).trans
    apply h.2.trans_eq
    unfold densityConstant
    field_simp
    ring
  · have hz' : density C 1 M z = 0 := by
      by_contra hn
      exact hz (density_support hm hn)
    simp [Set.indicator,f,hz']
  · by_cases hz : z ∈ E
    · have hz' : U ≤ |z.2| := by
        by_contra! h
        exact hz (abs_le.mp h.le)
      rw [Set.indicator_of_mem hz]
      dsimp only [f]
      have hy : 0 < M+|z.2| := by positivity
      have hv : 0 < U+|z.2| := by positivity
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) hy.le)]
      apply (mul_le_mul_of_nonneg_right (density_pointwise hb hm 1 z) hy.le).trans
      change 2*B/(M+|z.2|)^5 * (M+|z.2|) ≤ 32*B/U^2 * (1/(U+|z.2|)^2)
      calc
        _ = 32*B/(2*(M+|z.2|))^4 := by field_simp; ring
        _ ≤ 32*B/(U+|z.2|)^4 := by gcongr; linarith
        _ = 32*B/(U+|z.2|)^2 * (1/(U+|z.2|)^2) := by field_simp
        _ ≤ _ := by gcongr; simp
    rw [Set.indicator_of_notMem hz,abs_zero]
    positivity

omit [NeZero d] in
lemma density_integrable (hb : UniformBounds C d B) (hm : 4 ≤ M) (j : Fin 2) :
    Integrable (density C j M) (rowMeasure d) := by
  have h := (density_moment hb hm j (p := 0) (by decide)).1
  simp only [pow_zero,mul_one] at h
  refine h.mono' (measurable_density _ _ _).aestronglyMeasurable (.of_forall fun _ => ?_)
  exact (Real.norm_eq_abs _).le

lemma densityConstant_pos (hb : UniformBounds C d B) : 0 < densityConstant d B := by
  have := hb.one
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  unfold densityConstant
  positivity

end Kpz.Profile.Cut

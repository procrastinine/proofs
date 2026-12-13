import Kpz.Headline.TraceAnchorAverage
import Kpz.Headline.TraceAnchorUpper

/-!
# Tightness of a marked product compared with a spatial translation

The low-momentum estimate for a finite list also bounds its discrepancy
from a fixed spatial phase. This gives uniform integrability for each
fixed list, with constants allowed to depend on that list.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Anchor

open Kpz.Profile.Cut.JointRows

open Kpz.Transport Kpz.Rows.Gate

variable {N x p : ℝ}

lemma shift_bound (hn : 0 < N) (x p : ℝ) :
    ‖translation x N p - 1‖^2 ≤ x^2*p^2 := by
  have h : ‖translation x N p-1‖ ≤ |x| * |p| := by
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(x*N^2*chart N p))).trans ?_
    rw [Real.norm_eq_abs,abs_neg,abs_mul,abs_mul,abs_pow,abs_of_pos hn,chart,
      abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left Real.abs_arctan_le_abs (by norm_num)) (by positivity)).trans ?_
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2*N^2 by positivity)]
    apply le_of_eq
    field_simp
  simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h 2

private lemma bounded {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖a-b‖^2 ≤ 4 := by
  have h := norm_sub_le a b
  rw [ha,hb] at h
  norm_num at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)

omit [IsMarkovKernel κ] in
lemma word_small (J : JointRows hS q Q κ) (B : Board d) (N : ℝ) (y : ℝ × Y) :
    distance (modes J N) (fun _ : Fin B.count => 0) B.s B.L [] y =
      ‖word B (modes J N) y-1‖^2 := by
  have hn : (B.L++[]).Nodup := by
    rw [List.append_nil]
    exact (List.nodup_append.mp B.rect.distinct).1
  rw [distance_side (modes_unit J N) _ _ hn]
  rfl

private lemma integrable_pair {f : ℝ × Y → ℝ} {A : ℝ} (ha : 0 ≤ A)
    (hm : Measurable f) (hb : ∀ z, f z ∈ Icc (0:ℝ) 4)
    (hc : ∀ᵐ p ∂momentumMeasure, (∫ y, f (p,y) ∂κ p) ≤ A*p^2) :
    Integrable f (momentumMeasure ⊗ₘ κ) := by
  have hi (p : ℝ) : Integrable (fun y => f (p,y)) (κ p) :=
    (integrable_const 4).mono' (hm.comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall fun y => by rw [Real.norm_of_nonneg (hb _).1]; exact (hb _).2)
  refine (Measure.integrable_compProd_iff hm.aestronglyMeasurable).mpr
    ⟨.of_forall hi,?_⟩
  have hu := (Window.low_cost (show (0:ℝ)<2 by norm_num) 1).1
  have hv := (Window.high_cost (show (0:ℝ)<1 by norm_num)).1
  refine ((hu.const_mul (A/2)).add hv).mono'
    (hm.norm.stronglyMeasurable.integral_kernel_prod_right).aestronglyMeasurable ?_
  filter_upwards [hc] with p hp
  simp only [Real.norm_of_nonneg (hb _).1,Pi.add_apply]
  rw [Real.norm_of_nonneg (integral_nonneg fun y => (hb _).1)]
  by_cases hh : 1 < |p|
  · have he : (∫ y, f (p,y) ∂κ p) ≤ 4 := by
      simpa using integral_mono (hi p) (integrable_const (4:ℝ)) (fun y => (hb (p,y)).2)
    rw [Window.high,ite_eq_left hh]
    refine he.trans ?_
    unfold Window.low
    split <;> linarith [mul_nonneg ha (sq_nonneg (1*p))]
  rw [Window.low,ite_eq_left (show |p| < 2 by linarith),Window.high,ite_eq_right hh]
  exact hp.trans_eq (by ring)

def waveGap (J : JointRows hS q Q κ) (B : Board d) (x N : ℝ) (y : ℝ × Y) :=
  ‖word B (modes J N) y-translation x N y.1‖^2

lemma tight (J : JointRows hS q Q κ) (B : Board d) (x : ℝ)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) {l H : ℝ} (hl : 0 < l) (hH : 0 < H) :
    ∀ᶠ N : ℝ in atTop,
      Integrable (waveGap J B x N) (momentumMeasure ⊗ₘ chartKernel κ N) ∧
      (∫ y, waveGap J B x N y ∂momentumMeasure ⊗ₘ chartKernel κ N) ≤
        (∫ y in shell Prod.fst l H, waveGap J B x N y ∂momentumMeasure ⊗ₘ chartKernel κ N) +
          ((2*listSize d B.s+2*x^2)*l+4/H) := by
  filter_upwards [eventually_gt_atTop 0,conditional_list J hh ht hq
    (fun _ : Fin B.count => 0) B.s B.L []] with N hn hc
  simp_rw [word_small] at hc
  let A := 2*listSize d B.s+2*x^2
  have ha : 0 ≤ A := by unfold A listSize rowSize; positivity
  have hb (z) : waveGap J B x N z ∈ Icc (0:ℝ) 4 :=
    ⟨sq_nonneg _,bounded (word_unit (modes_unit J N) B z) (Complex.norm_exp_I_mul_ofReal _)⟩
  have hm := word_measurable (modes_measurable J N) B
  have hf : Measurable (waveGap J B x N) :=
    (hm.sub ((translation_measurable x N).comp measurable_fst)).norm.pow_const _
  have hv : ∀ᵐ p ∂momentumMeasure, (∫ y, waveGap J B x N (p,y) ∂chartKernel κ N p) ≤
      A*p^2 := by
    filter_upwards [hc] with p hp
    have hi : Integrable (fun y => ‖word B (modes J N) (p,y)-1‖^2) (chartKernel κ N p) := by
      refine (integrable_const 4).mono'
        (((hm.comp measurable_prodMk_left).sub measurable_const).norm.pow_const _).aestronglyMeasurable
        (.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact bounded (word_unit (modes_unit J N) B (p,y)) norm_one
    refine (via (a := fun y => word B (modes J N) (p,y)) (b := fun _ => translation x N p)
      (c := fun _ => 1) hi (integrable_const _)).trans ?_
    rw [integral_const,probReal_univ,one_smul]
    unfold A
    linarith only [hp,shift_bound hn x p]
  have hi := integrable_pair ha hf hb hv
  exact ⟨hi,(trim ha hi hb hv hl hH).2.2⟩

end Anchor

end Kpz.Headline.Static

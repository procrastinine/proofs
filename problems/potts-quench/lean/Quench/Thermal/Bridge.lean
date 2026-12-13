module

public import Quench.Thermal.Ratio

/-!
# Extending the amplitude across a time-dependent interval

The open strip has radius equal to the angular distance from zero.
A continuation of the spatial pair there supplies a continuation of
the normalized ratio. The half-turn relation gives the second interval.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex
open scoped Real

namespace Quench.Thermal

def width (θ : ℝ) := π - |π-θ|

def SpatialStrip (V : ℝ → ℂ → ℂ) : Prop :=
  ∀ θ ∈ Ioo 0 (2*π), ∃ H : ℂ → ℂ, (∀ z, |z.im| < width θ → AnalyticAt ℂ H z) ∧
    ∀ r : ℝ, r ≠ 0 → H r = V θ ↑|r|

variable {θ x b : ℝ} {z : ℂ} {V : ℝ → ℂ → ℂ}

theorem width_left (h : θ ≤ π) : width θ = θ := by
  rw [width,abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem width_right (h : π ≤ θ) : width θ = 2*π-θ := by
  rw [width,abs_of_nonpos (sub_nonpos.mpr h)]
  ring

theorem width_pos (h : θ ∈ Ioo 0 (2*π)) : 0 < width θ := by
  rcases le_total θ π with hθ|hθ
  · rw [width_left hθ];exact h.1
  · rw [width_right hθ];exact sub_pos.mpr h.2

theorem width_le (θ : ℝ) : width θ ≤ π := sub_le_self _ (abs_nonneg _)

theorem width_cos (θ : ℝ) : Real.cos (width θ) = Real.cos θ := by
  rcases le_total θ π with hθ|hθ
  · rw [width_left hθ]
  · rw [width_right hθ,Real.cos_two_pi_sub]

theorem denominator_im (θ : ℝ) (z : ℂ) :
    (denominator θ z).im = 2 * (Real.sinh z.re * Real.sin z.im) := by
  unfold denominator
  conv_lhs => rw [← re_add_im z,cosh_add,cosh_mul_I,sinh_mul_I]
  simp [mul_im,← ofReal_sinh,← ofReal_sin]

theorem denominator_slit (hθ : θ ∈ Ioo 0 (2*π)) (hz : |z.im| < width θ) :
    denominator θ z ∈ slitPlane := by
  have hp := hz.trans_le (width_le θ)
  by_cases hi : z.im = 0
  · have he : z = (z.re:ℂ) := by simpa [hi] using (re_add_im z).symm
    have hl := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (width_le θ) (width_pos hθ)
    rw [width_cos,Real.cos_zero] at hl
    left
    rw [he,denominator_real,ofReal_re]
    exact mul_pos zero_lt_two (sub_pos.mpr (hl.trans_le (Real.one_le_cosh _)))
  by_cases hr : z.re = 0
  · have he : z = (z.im:ℂ)*I := by simpa [hr] using (re_add_im z).symm
    have hl := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (width_le θ) hz
    rw [width_cos,Real.cos_abs] at hl
    left
    rw [he,denominator,cosh_mul_I,← ofReal_cos,← ofReal_cos,← ofReal_sub,← ofReal_ofNat,
      ← ofReal_mul,ofReal_re]
    exact mul_pos zero_lt_two (sub_pos.mpr hl)
  right
  rw [denominator_im]
  have hs : Real.sin z.im ≠ 0 := by
    rcases lt_or_gt_of_ne hi with h|h
    · have hh := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h)
        (show -z.im < π by linarith [(abs_lt.mp hp).1])
      simpa using hh.ne'
    · exact (Real.sin_pos_of_pos_of_lt_pi h (abs_lt.mp hp).2).ne'
  exact mul_ne_zero two_ne_zero (mul_ne_zero (Real.sinh_ne_zero.mpr hr) hs)

theorem inverse_strip (x : ℝ) (hθ : θ ∈ Ioo 0 (2*π)) (hz : |z.im| < width θ) :
    AnalyticAt ℂ (fun w => denominator θ w ^ (x:ℂ)) z := by
  have hd : DifferentiableOn ℂ (fun w => denominator θ w ^ (x:ℂ)) {w | |w.im| < width θ} :=
    fun w hw => ((show DifferentiableAt ℂ (denominator θ) w by unfold denominator;fun_prop).cpow_const
      (denominator_slit hθ hw)).differentiableWithinAt
  exact hd.analyticAt ((continuous_im.abs.tendsto z).eventually (gt_mem_nhds hz))

theorem right_strip_eq {d : ℝ} (hd : 0 < d) {F G : ℂ → ℂ}
    (hf : ∀ z, 0 < z.re → AnalyticAt ℂ F z) (hg : ∀ z, |z.im| < d → AnalyticAt ℂ G z)
    (hr : ∀ r : ℝ, 0 < r → F r = G r) (hz : 0 < z.re) (hi : |z.im| < d) :
    F z = G z := by
  let S := {w : ℂ | 0 < w.re} ∩ ({w : ℂ | -d < w.im} ∩ {w : ℂ | w.im < d})
  have hs : Convex ℝ S := (convex_halfSpace_gt reLm.isLinear 0).inter
    ((convex_halfSpace_gt imLm.isLinear (-d)).inter (convex_halfSpace_lt imLm.isLinear d))
  exact analytic_eq_of_real_ray (S := S) (fun w hw => hf w hw.1)
    (fun w hw => hg w (abs_lt.mpr hw.2)) hs.isPreconnected
    (by simp [S,hd]) hr (show z ∈ S from ⟨hz,abs_lt.mp hi⟩)

theorem TransferData.central (h : TransferData V x b) (hs : SpatialStrip V)
    (hθ : θ ∈ Ioo 0 (2*π)) (hz : |z.im| < width θ) : Continues (radial V x θ) z := by
  obtain ⟨H,ha,he⟩ := hs θ hθ
  let G (w : ℂ) := H w * denominator θ w ^ (x:ℂ)
  have hg (w) (hw : |w.im| < width θ) : AnalyticAt ℂ G w :=
    (ha w hw).mul (inverse_strip x hθ hw)
  have hr (s : ℝ) (hs : 0 < s) : ratio V x θ s = G s := by
    unfold G
    rw [he s hs.ne',abs_of_pos hs,ratio,inverseBranch_real x θ hs,denominator_real,
      ofReal_cpow (cylinder_gap hs θ).le]
  have hl (s : ℝ) (hs : 0 < s) : ratio V x θ s = G (-s) := by
    rw [hr s hs]
    unfold G
    rw [denominator_even,← ofReal_neg,he _ (neg_ne_zero.mpr hs.ne'),he _ hs.ne',abs_neg]
  refine ⟨G,hg _ hz,?_⟩
  filter_upwards [(continuous_im.abs.tendsto z).eventually (gt_mem_nhds hz)] with w hw
  intro hn
  rcases lt_or_gt_of_ne (show w.re ≠ 0 from hn) with hp|hp
  · have ha' (v : ℂ) (hv : |v.im| < width θ) : AnalyticAt ℂ (fun u => G (-u)) v :=
      (hg (-v) (by simpa using hv)).comp (f := fun u => -u) (by fun_prop)
    have ht := right_strip_eq (z := -w) (width_pos hθ) (fun _ => h.ratio_analytic θ) ha' hl
      (by rw [neg_re];exact neg_pos.mpr hp) (by simpa using hw)
    simpa only [radial,reflectRight,ite_eq_right hp.not_gt,neg_neg] using ht
  · rw [radial,reflectRight,ite_eq_left hp]
    exact right_strip_eq (width_pos hθ) (fun _ => h.ratio_analytic θ) hg hr hp hw

theorem TransferData.radialData (h : TransferData V x b) (hs : SpatialStrip V)
    (hx : 0 < x) (hx' : x < 1) (hb : b < 1+x) (hθ : θ ∈ Ioo 0 π) :
    RadialData (radial V x θ) θ x b := by
  refine ⟨hθ,⟨by linarith,hb⟩,h.analytic_radial θ,fun _ hz => h.periodic_radial θ hz,
    fun z hz => h.central hs ⟨hθ.1,by linarith [hθ.2,Real.pi_pos]⟩
      (by rwa [width_left hθ.2.le]),fun z hz => ?_,fun _ hc hi => h.edge_estimate hx hc hi,
    h.ends hx θ⟩
  have hp : θ+π ∈ Ioo 0 (2*π) := ⟨by linarith [hθ.1,Real.pi_pos],by linarith [hθ.2]⟩
  refine Continues.of_shift (t := -π) (G := radial V x (θ+π)) (h.central hs hp ?_) ?_
  · rw [translate_im,width_right (by linarith [hθ.1]),← sub_eq_add_neg]
    linarith
  · intro w hw
    rw [← h.radial_phase θ (translate_mem _ hw),translate_add]
    simp [translate]

end Quench.Thermal
end

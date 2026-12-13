import Kpz.Profile.WaveUniformArcCost
import Kpz.Profile.WaveUniformAngularInput

/-!
# Uniform error of the clock of a line

A small perturbation of the rapidity keeps the spectral poles away
from the disk. The error in the squared logarithmic increment is
bounded by a constant times the mesh and the squared line width.
The last factor permits summation without a bound on the number
of lines.
-/

noncomputable section

open Real Filter Set Matrix
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {R v δ : ℝ} {a : RowLabel} {w : ℂ} {n : ℕ}

lemma small_of_mesh (hr : 0 < R) (hm : δ*R ≤ 1/4) (hv : |v*R| ≤ 1/4)
    (hw : a.r ≤ δ) (ha : |a.v-v| ≤ δ) : Small R a := by
  have ht := mul_le_mul_of_nonneg_right ha hr.le
  have he : |a.v*R-v*R| ≤ δ*R := by
    rw [← sub_mul,abs_mul,abs_of_pos hr]
    exact ht
  constructor
  · linarith only [he,hv,hm,abs_sub_abs_le_abs_sub (a.v*R) (v*R)]
  · rw [abs_of_pos hr]
    linarith only [hm,mul_le_mul_of_nonneg_right hw hr.le]

lemma argument_bound (hr : 0 < R) (h : Small R a) (hw : ‖w‖ = 1) :
    |((Argument.rational R a h).value w).re| ≤ 3*a.r*R := by
  have ha := rational_error h hw.le
  have hh : Complex.I * R * a.r * w / (1 + (a.v*R:ℝ) * w) =
      (a.r:ℂ) * response R a.v w := by rw [response]; ring
  rw [hh,abs_of_pos hr] at ha
  have hx := h.2
  rw [abs_of_pos hr] at hx
  have hp := mul_pos a.positive hr
  refine (Complex.abs_re_le_norm _).trans ((norm_le_norm_sub_add _ ((a.r:ℂ)*response R a.v w)).trans ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg a.positive.le]
  linarith only [ha,mul_le_mul_of_nonneg_left (response_bound hr h.1 hw) a.positive.le,
    mul_le_mul_of_nonneg_left hx hp.le]

lemma argument_linear (hr : 0 < R) (h : Small R a) (hw : ‖w‖ = 1)
    (hv : |v*R| ≤ 1/2) (hd : a.r ≤ δ) (ha : |a.v-v| ≤ δ) :
    |((Argument.rational R a h).value w).re - a.r * (response R v w).re| ≤
      6*a.r*R^2*δ := by
  have ht := rational_error h hw.le
  have hh : Complex.I * R * a.r * w / (1 + (a.v*R:ℝ) * w) =
      (a.r:ℂ) * response R a.v w := by rw [response]; ring
  rw [hh,abs_of_pos hr] at ht
  have he := (Complex.abs_re_le_norm _).trans ht
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at he
  have hy := (Complex.abs_re_le_norm _).trans (response_diff hr h.1 hv hw)
  rw [Complex.sub_re] at hy
  refine (abs_sub_le _ (a.r*(response R a.v w).re) _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos a.positive]
  have hy' := hy.trans (mul_le_mul_of_nonneg_left ha (by positivity))
  have hp := a.positive
  linarith only [he,mul_le_mul_of_nonneg_left hy' hp.le,
    mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ a.r*R^2)]

theorem argument_square (hr : 0 < R) (h : Small R a)
    (hv : |v*R| ≤ 1/4) (hd : a.r ≤ δ) (ha : |a.v-v| ≤ δ) (θ : ℝ) :
    |((Argument.rational R a h).value (-Arc.arc θ)).re ^ 2 - a.r^2 * clockDensity R θ v|
      ≤ 30 * R^3 * δ * a.r^2 := by
  have hw : ‖-Arc.arc θ‖ = 1 := by rw [norm_neg,Arc.arc_norm]
  have hh := hv.trans (by norm_num : (1:ℝ)/4 ≤ 1/2)
  have hl := argument_linear hr h hw hh hd ha
  have hx : |a.r*(response R v (-Arc.arc θ)).re| ≤ a.r*(2*R) := by
    rw [abs_mul,abs_of_pos a.positive]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      (response_bound hr hh hw)) a.positive.le
  have hb := (abs_add_le _ _).trans (add_le_add (argument_bound hr h hw) hx)
  rw [clockDensity,← mul_pow,sq_sub_sq,abs_mul,mul_comm]
  exact (mul_le_mul hl hb (abs_nonneg _) ((abs_nonneg _).trans hl)).trans_eq (by ring)

theorem fine_at_origin (n : ℕ) (hn : 0 < n) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : ℝ, |z| ≤ η → ∀ r : ℕ, r < n →
      Fine n r z ∧ Fine n r (-z) := by
  have h : ∀ᶠ z in 𝓝 (0:ℝ), ∀ r : Fin n, Fine n r.val z :=
    eventually_all.mpr fun r => fine (by exact_mod_cast hn : 0 < (n:ℝ)) _
  obtain ⟨η,hη,hh⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨η/2,half_pos hη,fun z hz r hr => ?_⟩
  have hp : |z| < η := hz.trans_lt (half_lt_self hη)
  exact ⟨hh (by rwa [Real.dist_eq,sub_zero]) ⟨r,hr⟩,
    hh (by rwa [Real.dist_eq,sub_zero,abs_neg]) ⟨r,hr⟩⟩

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne

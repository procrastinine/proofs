module

public import Quench.Massive.Quadrature
public import Mathlib.Analysis.Complex.Liouville

/-!
# Uniform derivative and Taylor bounds away from the boundary of a periodic strip
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace Quench.Bethe.Massive

variable {n j : ℕ} {r a b : ℝ} {z c : ℂ}

def band (b : ℝ) := {z : ℂ | |z.im| ≤ b}

theorem band_convex (b : ℝ) : Convex ℝ (band b) := by
  have h : band b = Complex.imCLM ⁻¹' Set.Icc (-b) b := by
    ext x
    exact abs_le (a := x.im) (b := b)
  rw [h]
  exact (convex_Icc _ _).linear_preimage Complex.imCLM.toLinearMap

theorem band_nhds (hz : |z.im| < b) : band b ∈ 𝓝 z :=
  Filter.mem_of_superset ((isOpen_lt (by fun_prop : Continuous fun x : ℂ => |x.im|)
    (continuous_const (y := b))).mem_nhds hz) fun _ h => le_of_lt h

theorem band_ball (hz : |z.im| ≤ a) : Metric.closedBall z (b-a) ⊆ band b := by
  intro w hw
  have h := (Complex.abs_im_le_norm (w-z)).trans
    (show ‖w-z‖ ≤ b-a from by simpa [Metric.mem_closedBall,dist_eq_norm] using hw)
  rw [Complex.sub_im] at h
  show |w.im| ≤ b
  linarith [abs_sub_abs_le_abs_sub w.im z.im]

variable {f g : ℂ → ℂ} {M N : ℝ}

theorem strip_exists (hp : Function.Periodic f 1)
    (hd : ∀ z, |z.im| ≤ b → DifferentiableAt ℂ f z) :
    ∃ M : ℝ, 0 < M ∧ Strip f b M := by
  have hc : IsCompact (Metric.closedBall (0:ℂ) (1+b) ∩ band b) :=
    (isCompact_closedBall ..).inter_right (isClosed_le (by fun_prop) continuous_const)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn
    (f := f) (fun z hz => (hd z hz.2).continuousAt.continuousWithinAt)
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun z _ => hp z,hd,?_⟩
  intro z hz
  have he := (hp.zsmul ⌊z.re⌋).sub_eq z
  rw [zsmul_eq_mul,mul_one] at he
  rw [← he]
  apply (hM _ _).trans (le_max_right _ _)
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.sub_re,Complex.sub_im,Complex.intCast_re,Complex.intCast_im,sub_zero]
    suffices hx : |Int.fract z.re| ≤ 1 from add_le_add hx hz
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · simpa [band] using hz

namespace Strip

variable (hf : Strip f b M)
include hf

theorem mono (h : a ≤ b) (hM : M ≤ N) : Strip f a N where
  periodic z hz := hf.periodic z (hz.trans h)
  diff z hz := hf.diff z (hz.trans h)
  bound z hz := (hf.bound z (hz.trans h)).trans hM

theorem mul (hg : Strip g b N) : Strip (fun x => f x*g x) b (M*N) where
  periodic z hz := by rw [hf.periodic z hz,hg.periodic z hz]
  diff z hz := (hf.diff z hz).mul (hg.diff z hz)
  bound z hz := by
    rw [norm_mul]
    exact mul_le_mul (hf.bound z hz) (hg.bound z hz) (norm_nonneg _)
      ((norm_nonneg _).trans (hf.bound z hz))

theorem analytic (hz : |z.im| < b) : AnalyticAt ℂ f z :=
  DifferentiableOn.analyticAt (s := band b)
    (fun x hx => (hf.diff x hx).differentiableWithinAt) (band_nhds hz)

theorem slope (h : a < b) : Strip (deriv f) a (M/(b-a)) where
  periodic z hz := by
    rw [← deriv_comp_add_const]
    exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
      (band_nhds (hz.trans_lt h)) fun w hw => hf.periodic w hw)
  diff z hz := (hf.analytic (hz.trans_lt h)).deriv.differentiableAt
  bound z hz := by
    have hd : DifferentiableOn ℂ f (band b) := fun w hw => (hf.diff w hw).differentiableWithinAt
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (sub_pos.mpr h)
      (hd.diffContOnCl_ball (band_ball hz))
        (fun w hw => hf.bound w (band_ball hz (Metric.sphere_subset_closedBall hw)))

theorem change (h : a < b) {y : ℂ} (hz : |z.im| ≤ a) (hy : |y.im| ≤ a) :
    ‖f z - f y‖ ≤ M/(b-a) * ‖z-y‖ :=
  (band_convex a).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => hf.diff w (le_trans hw h.le)) (hf.slope h).bound hy hz

theorem quadratic {d : ℝ} (h : a < d) (h' : d < b) {y : ℂ}
    (hz : |z.im| ≤ a) (hy : |y.im| ≤ a) :
    ‖f z - f y - deriv f y*(z-y)‖ ≤ M/(b-d)/(d-a) * ‖z-y‖^2 := by
  let s := band a ∩ Metric.closedBall y ‖z-y‖
  have hc : Convex ℝ s := (band_convex a).inter (convex_closedBall ..)
  have hx : z ∈ s := ⟨hz,by simp [dist_eq_norm]⟩
  have hw : y ∈ s := ⟨hy,Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hd (w : ℂ) (hws : w ∈ s) :
      HasDerivWithinAt (fun x => f x - deriv f y * x) (deriv f w - deriv f y) s w := by
    have hw' := (hf.diff w (le_trans hws.1 (h.trans h').le)).hasDerivAt
    simpa using! (hw'.sub ((hasDerivAt_id' w).const_mul (deriv f y))).hasDerivWithinAt (s := s)
  have hs (w : ℂ) (hws : w ∈ s) :
      ‖deriv f w - deriv f y‖ ≤ M/(b-d)/(d-a) * ‖z-y‖ := by
    apply ((hf.slope h').change h hws.1 hy).trans
    have hm := hf.nonneg ((abs_nonneg _).trans (hy.trans (h.trans h').le))
    exact mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall,dist_eq_norm] using hws.2)
      (div_nonneg (div_nonneg hm (sub_nonneg.mpr h'.le)) (sub_nonneg.mpr h.le))
  have ht := hc.norm_image_sub_le_of_norm_hasDerivWithin_le hd hs hw hx
  rw [sq,← mul_assoc,show f z - f y - deriv f y*(z-y) = f z - deriv f y*z - (f y - deriv f y*y) by ring]
  exact ht

end Strip

end Quench.Bethe.Massive
end

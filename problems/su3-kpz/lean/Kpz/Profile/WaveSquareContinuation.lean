module

public import Kpz.Profile.WaveSquareGeometry
public import Kpz.Profile.WaveSquareHalfDisk
public import Kpz.Profile.WaveUniformAperture

/-!
# Continuation in the two spectral variables

Both coordinates of the physical evaluation point are lifted to the same
height in one half disk. The single interpolation exponent thus applies to
the pair, even if one of the two arguments lies on the Cauchy circle.
-/

@[expose] public section

noncomputable section

open Real Set Metric

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {u x d : ℝ} {w : Window} {z : ℂ}

def aperture (w : Window) (u x : ℝ) : ℝ := w.radius * step u x

/-- A small margin permits using intervals of radius 1/200 for the real estimates. -/
def Reach (w : Window) (z : ℂ) : Prop := |z.re| + |z.im|/w.depth ≤ 0.995

private def lift (w : Window) (z a : ℂ) := z.re + a*(z.im/w.depth:ℝ)

private lemma lift_margin (hz : Reach w z) {a : ℂ} (ha : ‖a‖ ≤ 1) : ‖lift w z a‖ ≤ 0.995 := by
  have hp := w.depth_bounds.1
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_div,abs_of_pos hp]
  exact (add_le_add le_rfl (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hp.le)
    ha)).trans hz

private lemma lift_bound (hz : Reach w z) {a : ℂ} (ha : ‖a‖ ≤ 1) : ‖lift w z a‖ ≤ 1 :=
  (lift_margin hz ha).trans (by norm_num)

private lemma lift_real (w : Window) (z : ℂ) {a : ℂ} (ha : a.im = 0) :
    (lift w z a).im = 0 := by simp [lift,ha]

private lemma lift_exact (w : Window) (z : ℂ) : lift w z (w.depth*Complex.I) = z := by
  have h₀ : (w.depth:ℂ) ≠ 0 := by exact_mod_cast w.depth_bounds.1.ne'
  rw [lift,Complex.ofReal_div,
    show (w.depth:ℂ) * Complex.I * ((z.im:ℂ)/w.depth) = z.im*Complex.I by field_simp]
  exact Complex.re_add_im z

/-- The real estimates use the same coordinates as the complex bidisk. -/
def RealBound (f : ℂ × ℂ → ℂ) (m : ℝ) : Prop :=
  ∀ z v : ℂ, ‖z‖ ≤ 0.995 → ‖v‖ ≤ 0.995 → z.im = 0 → v.im = 0 → ‖f (z,v)‖ ≤ m

def DiskBound (f : ℂ × ℂ → ℂ) (M : ℝ) : Prop :=
  ∀ z v : ℂ, ‖z‖ ≤ 1 → ‖v‖ ≤ 1 → ‖f (z,v)‖ ≤ M

theorem interpolate {f : ℂ × ℂ → ℂ} {v : ℂ} (hd : Large d)
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hc : DiskBound f (major w (length d)))
    (hr : RealBound f (minor (length d))) (hz : Reach w z) (hv : Reach w v) :
    ‖f (z,v)‖ ≤ envelope w (length d) := by
  let G := fun a => (lift w z a,lift w v a)
  have hg : DifferentiableOn ℂ G (closedBall 0 1) := by unfold G lift; fun_prop
  have hmap : MapsTo G (closedBall 0 1) (closedBall 0 1) := by
    intro a ha
    simp only [mem_closedBall,dist_zero_right] at ha ⊢
    rw [Prod.norm_def,max_le_iff]
    exact ⟨lift_bound hz ha,lift_bound hv ha⟩
  have hl : 1 < length d := lt_of_lt_of_le (by norm_num) (length_lower hd)
  have hh := HalfDisk.estimate (f := f ∘ G) (minor_pos hl)
    (major_pos w (zero_lt_one.trans hl)) (log_order w hd) (hf.comp hg hmap)
    (fun _ ha => hc _ _ (lift_bound hz ha) (lift_bound hv ha))
    (fun _ ha hi => hr _ _ (lift_margin hz ha) (lift_margin hv ha)
      (lift_real w z hi) (lift_real w v hi))
    w.depth_bounds.1 w.depth_bounds.2 w.weight
  simpa only [Function.comp_apply,G,lift_exact,envelope] using hh

private lemma short_log {b : ℂ} (hg : Geometry u x)
    (hb : ‖b‖ ≤ u/64) : ‖Complex.log (1+b)‖ ≤ 0.016*u := by
  have hu := hg.positive
  have hs := hg.small
  have hb' : ‖b‖ < 1/2 := by linarith only [hb,hs]
  have hh : (1-‖b‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith only [hb'])]
    linarith only [hb']
  apply (Complex.norm_log_one_add_le (by linarith only [hb'] : ‖b‖ < 1)).trans
  have hh' := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb 2) hh
    (inv_nonneg.mpr (by linarith only [hb'])) (sq_nonneg _)
  linarith only [hh',hb,hu,mul_le_mul_of_nonneg_right hs hu.le]

lemma Window.radius_positive (w : Window) : 0 < w.radius := by
  cases w <;> norm_num [Window.radius]

lemma aperture_pos (w : Window) (h : Geometry u x) : 0 < aperture w u x :=
  mul_pos w.radius_positive (h.positive.trans_le h.step_bounds.1)

private lemma fits {a b : ℝ} (hg : Geometry u x) (hw : w.available d x)
    (ha : |a| * aperture w u x ≤ 0.016 * u)
    (hb : |b| * aperture w u x ≤ (x/4+0.016001)*u) :
    |a| + |b|/w.depth ≤ 0.995 := by
  have ht : 0 < aperture w u x := aperture_pos w hg
  have hu := mul_le_mul_of_nonneg_left hg.step_bounds.1 w.radius_positive.le
  apply (mul_le_mul_iff_left₀ ht).mp
  unfold aperture at *
  cases w with
  | near =>
    have hx : x ≤ 1.8 := hw
    norm_num [Window.radius,Window.depth] at ha hb hu ⊢
    linarith only [ha,hb,hu,mul_le_mul_of_nonneg_right hx hg.positive.le,hg.positive]
  | far =>
    norm_num [Window.radius,Window.depth] at ha hb hu ⊢
    linarith only [ha,hb,hu,mul_le_mul_of_nonneg_right hg.upper hg.positive.le,hg.positive]

lemma reach_ball {b : ℂ} (hg : Geometry u x) (hw : w.available d x)
    (hb : b ∈ closedBall (-(scale u x:ℂ)) (u/64)) :
    ∃ z, Reach w z ∧ spectral (aperture w u x) z = b := by
  let a := scale u x
  let r := aperture w u x
  have hr : 0 < r := aperture_pos w hg
  have ha : 1 ≤ a := hg.scale_bounds.1
  have hp : 0 < a := zero_lt_one.trans_le ha
  let q := (b+a) / (-(a:ℂ))
  have hq : ‖q‖ ≤ u/64 := by
    rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add] at hb
    unfold q
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact (div_le_self (norm_nonneg _) ha).trans hb
  have hn : 1+q ≠ 0 := by
    intro he
    have hx : q = -1 := by linear_combination he
    rw [hx,norm_neg,norm_one] at hq
    linarith only [hq,hg.small]
  let v := Complex.log (1+q)
  let z := -Complex.I * ((log a:ℂ)+v) / (r:ℂ)
  have hv : ‖v‖ ≤ 0.016*u := short_log hg hq
  refine ⟨z,?_,?_⟩
  · have hre : z.re = v.im/r := by
      unfold z
      rw [Complex.div_ofReal_re]
      simp
    have him : z.im = -(log a+v.re)/r := by
      unfold z
      rw [Complex.div_ofReal_im]
      simp
    apply fits hg hw
    · rw [hre,abs_div,abs_of_pos hr,div_mul_cancel₀ _ hr.ne']
      exact (Complex.abs_im_le_norm v).trans hv
    rw [him,abs_div,abs_neg,abs_of_pos hr,div_mul_cancel₀ _ hr.ne']
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (Real.log_nonneg ha)]
    have hl : log a ≤ (x/4+0.000001)*u := hg.log_scale
    linarith only [hl,(Complex.abs_re_le_norm v).trans hv]
  · have hr₀ : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have ha₀ : (a:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have he : Complex.I * r * z = (log a:ℂ)+v := by
      unfold z
      rw [mul_div_assoc',← mul_assoc,show Complex.I*(r:ℂ)*(-Complex.I) = r by
        rw [mul_neg, mul_right_comm, Complex.I_mul_I]; ring]
      field_simp
    change spectral r z = b
    rw [spectral, he, Complex.exp_add,← Complex.ofReal_exp,Real.exp_log hp,
      show Complex.exp v = 1+q from Complex.exp_log hn]
    unfold q
    field_simp
    ring

theorem circle_bound {F : ℂ × ℂ → ℂ} (hd : Large d) (hg : Geometry u x) (hw : w.available d x)
    (hf : DifferentiableOn ℂ (coordinates (aperture w u x) F) (closedBall 0 1))
    (hc : DiskBound (coordinates (aperture w u x) F) (major w (length d)))
    (hr : RealBound (coordinates (aperture w u x) F) (minor (length d))) :
    ∀ b ∈ sphere (-(scale u x:ℂ)) (u/64), ‖F (-(scale u x:ℂ),b)‖ ≤ envelope w (length d) := by
  have hu := hg.positive
  obtain ⟨z,hz,hz'⟩ := reach_ball hg hw
    (mem_closedBall_self (by positivity) : -(scale u x:ℂ) ∈ _)
  intro b hb
  obtain ⟨v,hv,hv'⟩ := reach_ball hg hw (sphere_subset_closedBall hb)
  simpa only [coordinates,hz',hv'] using interpolate hd hf hc hr hz hv

end Kpz.Profile.UniformColour.Certificate.Square

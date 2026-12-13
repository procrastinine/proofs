module

public import Kpz.Profile.WaveSquareAscoli
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.Liouville

/-!
# Extending a finite analytic curve

Each finite product is analytic only on a growing disk. To work on one fixed
function space we keep the values on the inner disk and extend radially. The
bound for a fixed smaller disk uses a circle average at twice its radius.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Real Filter
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

def clip (r : ℝ) (z : ℂ) := (r / max r ‖z‖) • z

lemma clip_continuous {r : ℝ} (hr : 0 < r) : Continuous (clip r) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    fun _ => (hr.trans_le (le_max_left _ _)).ne').smul continuous_id

lemma clip_id {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r) : clip r z = z := by
  rw [clip,max_eq_left hz,div_self hr.ne',one_smul]

lemma clip_le {r : ℝ} (hr : 0 < r) (z : ℂ) : ‖clip r z‖ ≤ min r ‖z‖ := by
  have hu : 0 < max r ‖z‖ := hr.trans_le (le_max_left _ _)
  rw [clip,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr hu)]
  refine le_min ?_ ?_
  · rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hu).mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le)
  · exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hu).mpr (le_max_left _ _))

lemma clip_lip {r : ℝ} (hr : 0 < r) (z w : ℂ) :
    dist (clip r z) (clip r w) ≤ 2 * dist z w := by
  let a := max r ‖z‖
  let b := max r ‖w‖
  have ha : 0 < a := hr.trans_le (le_max_left _ _)
  have hb : 0 < b := hr.trans_le (le_max_left _ _)
  have h1 : a ≤ b + ‖z-w‖ := by
    refine max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (norm_nonneg _))) ?_
    have hb' : ‖w‖ ≤ b := le_max_right _ _
    linarith [norm_sub_norm_le z w]
  have h2 : b ≤ a + ‖z-w‖ := by
    refine max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (norm_nonneg _))) ?_
    rw [norm_sub_rev]
    have ha' : ‖z‖ ≤ a := le_max_right _ _
    linarith [norm_sub_norm_le w z]
  have hab : |b-a| ≤ ‖z-w‖ := abs_le.mpr ⟨by linarith,by linarith⟩
  have h3 : r/a ≤ 1 := (div_le_one ha).mpr (le_max_left _ _)
  rw [dist_eq_norm,dist_eq_norm]
  change ‖(r/a) • z - (r/b) • w‖ ≤ _
  rw [show (r/a) • z - (r/b) • w = (r/a) • (z-w) + (r/a-r/b) • w by
    rw [smul_sub,sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (div_pos hr ha),show r/a-r/b = (r/a)*((b-a)/b) by field_simp,
    abs_mul,abs_of_pos (div_pos hr ha),abs_div,abs_of_pos hb,two_mul]
  refine add_le_add (mul_le_of_le_one_left (norm_nonneg _) h3) ?_
  rw [mul_assoc,div_mul_eq_mul_div |b-a| b ‖w‖]
  exact (mul_le_of_le_one_left (by positivity) h3).trans
    ((div_le_iff₀ hb).mpr (mul_le_mul hab (le_max_right _ _) (norm_nonneg _) (norm_nonneg _)))

variable {f : ℂ → ℂ} {R : ℝ}

def envelope (f : ℂ → ℂ) (R : ℝ) := circleAverage (fun z => ‖f z‖) 0 R

lemma envelope_pos (f : ℂ → ℂ) (R : ℝ) : 0 ≤ envelope f R :=
  circleAverage_nonneg_of_nonneg (fun _ _ => norm_nonneg _)

lemma inner (hR : 0 < R) (h : ∀ z, ‖z‖ ≤ R → DifferentiableAt ℂ f z)
    {w : ℂ} (hw : ‖w‖ ≤ 3*R/4) : ‖f w‖ ≤ 4 * envelope f R := by
  have hd : DiffContOnCl ℂ f (ball 0 |R|) := by
    apply DifferentiableOn.diffContOnCl
    rw [abs_of_pos hR,closure_ball _ hR.ne']
    exact fun z hz => (h z (mem_closedBall_zero_iff.mp hz)).differentiableWithinAt
  have hb : w ∈ ball (0:ℂ) |R| := by
    rw [mem_ball_zero_iff,abs_of_pos hR]; linarith
  have hc : ContinuousOn f (sphere 0 R) :=
    fun z hz => (h z (mem_sphere_zero_iff_norm.mp hz).le).continuousAt.continuousWithinAt
  have hn : ∀ z ∈ sphere 0 R, z-w ≠ 0 := by
    rintro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact sub_ne_zero.mpr (fun e => by subst w; linarith)
  rw [← hd.circleAverage_smul_div hb]
  refine norm_circleAverage_le_circleAverage_norm.trans ?_
  unfold envelope
  rw [← smul_eq_mul, ← circleAverage_fun_smul]
  apply circleAverage_mono
  · apply ContinuousOn.circleIntegrable hR.le
    exact (((continuousOn_id.sub continuousOn_const).div
      (continuousOn_id.sub continuousOn_const) hn).smul hc).norm
  · exact ContinuousOn.circleIntegrable hR.le (continuousOn_const (c := (4:ℝ)) |>.smul hc.norm)
  · intro z hz
    rw [abs_of_pos hR,mem_sphere_zero_iff_norm] at hz
    rw [norm_smul,norm_div,sub_zero,hz,smul_eq_mul]
    have ht : R/4 ≤ ‖z-w‖ := by linarith [norm_sub_norm_le z w]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith : 0 < ‖z-w‖)).mpr
      (by linarith)) (norm_nonneg _)

lemma inner_lip (hR : 1/2 ≤ R) (h : ∀ z, ‖z‖ ≤ R → DifferentiableAt ℂ f z)
    {z w : ℂ} (hz : ‖z‖ ≤ R/2) (hw : ‖w‖ ≤ R/2) :
    dist (f z) (f w) ≤ (32 * envelope f R) * dist z w := by
  have hr : 0 < R := by linarith
  rw [dist_eq_norm,dist_eq_norm]
  refine (convex_closedBall (0:ℂ) (R/2)).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℂ) ?_ ?_ (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hz)
  · intro x hx
    exact h x ((mem_closedBall_zero_iff.mp hx).trans (by linarith))
  · intro x hx
    rw [mem_closedBall_zero_iff] at hx
    have hb : ∀ y ∈ closedBall x (R/4), ‖y‖ ≤ 3*R/4 := by
      intro y hy
      rw [mem_closedBall,dist_eq_norm] at hy
      linarith [norm_sub_norm_le y x]
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (show 0 < R/4 by positivity) ?_ (fun y hy => inner hr h
        (hb y (sphere_subset_closedBall hy)))).trans ?_
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by positivity : R/4 ≠ 0)]
      exact fun y hy => (h y ((hb y hy).trans (by linarith))).differentiableWithinAt
    · rw [div_le_iff₀ (show 0 < R/4 by positivity)]
      nlinarith [envelope_pos f R]

lemma clipped (hR : 1/2 ≤ R) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : min r n ≤ R/2)
    (h : ∀ z, ‖z‖ ≤ R → DifferentiableAt ℂ f z) :
    Bound n (64 * envelope f R) (f ∘ clip r) := by
  have hh (z : ℂ) (hz : ‖z‖ ≤ n) : ‖clip r z‖ ≤ R/2 :=
    (clip_le hr z).trans ((min_le_min le_rfl hz).trans hn)
  constructor
  · intro z hz
    exact (inner (by linarith : 0 < R) h (show ‖clip r z‖ ≤ 3*R/4 by
      linarith [hh z hz])).trans (by linarith [envelope_pos f R])
  · intro z w hz hw
    refine (inner_lip hR h (hh z hz) (hh w hw)).trans ?_
    have h0 := envelope_pos f R
    exact (mul_le_mul_of_nonneg_left (clip_lip hr z w) (by positivity :
      0 ≤ 32 * envelope f R)).trans (by ring_nf; exact le_rfl)

end Kpz.Profile.UniformColour.Certificate.Square.Disk

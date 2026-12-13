module

public import Quench.Thermal.LevelGrowth

/-!
# Spacelike control from midpoint moments

The strip from midpoint moments has precisely the width needed for
the open angular square. On any smaller square the imaginary part
of the spatial pair is bounded by a constant times the real part
of its argument. No level restrictions are used in this estimate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

open Complex

def centerAngle (x y : ℝ) := π+(x+y)/2
def centerTime (x y : ℝ) := (y-x)/2

def centerWave (r : ℝ) (q : Lab) :=
  transferWave (centerAngle q.1 q.2) (translate (centerTime q.1 q.2) r)

def centerIm (τ : Measure Transfer) (r : ℝ) (q : Lab) :=
  (spatial τ (centerAngle q.1 q.2) (translate (centerTime q.1 q.2) r)).im

variable {τ : Measure Transfer} {μ : Measure Lab} {b r a d θ : ℝ}
  {C : ℝ → ℝ → ℝ} {z : ℂ} {q : Lab}

theorem centerWave_norm (r : ℝ) (q : Lab) (p : Transfer) :
    ‖centerWave r q p‖ = transferHeat r p := by
  rw [centerWave,transferWave_norm,translate_re,ofReal_re]

theorem center_bound (hx : |q.1| ≤ a) (hy : |q.2| ≤ a) (r : ℝ) :
    |(translate (centerTime q.1 q.2) r).im| + |π-(↑(centerAngle q.1 q.2):ℂ).re| ≤ a := by
  rw [translate_im,ofReal_im,zero_add,ofReal_re]
  unfold centerTime centerAngle
  rcases abs_le.mp hx with ⟨h₁,h₂⟩
  rcases abs_le.mp hy with ⟨h₃,h₄⟩
  rw [abs_eq_max_neg,abs_eq_max_neg,← max_add_add_left,← max_add_add_right,← max_add_add_right]
  simp only [max_le_iff]
  constructor <;> constructor <;> linarith

theorem CylinderSpectrum.continue_transfer (h : CylinderSpectrum τ μ C b)
    (hp : ExponentialMoments μ Prod.fst) (hz : 0 < z.re)
    (ha : |z.im| + |π-θ| < π) :
    spatial τ θ z = Thermal.midpoint μ z θ := by
  have hθ : θ ∈ Ioo 0 (2*π) := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans_lt ha)
    constructor <;> linarith
  have ht : MidpointTails μ := ⟨hp,h.energy⟩
  refine right_strip_eq (width_pos hθ) (G := fun w => Thermal.midpoint μ w θ)
    (fun _ hw => h.growth.analytic θ hw) (fun w hw => ?_) (fun s hs => ?_) hz
    (by unfold width;linarith)
  · exact ht.analytic (u := id) (v := fun _ => θ) analyticAt_id analyticAt_const
      (by change |w.im| + |π-θ| < π;unfold width at hw;linarith)
  · exact (h.transfer θ hθ s hs).trans (h.midpoint s hs.ne' θ hθ).symm

theorem majorant_le (ha : 0 ≤ a) (q : Lab) :
    majorant a q ≤ 2 * Real.exp (a * max |q.1| |q.2|) := by
  rw [majorant,two_mul]
  exact add_le_add (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) ha))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) ha))

theorem exp_le_majorant (a : ℝ) (q : Lab) :
    Real.exp (a * max |q.1| |q.2|) ≤ majorant a q := by
  rcases le_total |q.1| |q.2| with hh|hh
  · rw [max_eq_right hh,majorant]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  · rw [max_eq_left hh,majorant]
    exact le_add_of_nonneg_right (Real.exp_pos _).le

theorem majorant_momentum (ha : 0 ≤ a) (hd : a < d) (q : Lab) :
    majorant a q * |q.1| ≤ 2/(d-a) * majorant d q := by
  let m := max |q.1| |q.2|
  have hm : |q.1| * (d-a) ≤ Real.exp ((d-a)*m) := by
    have ht := mul_le_mul_of_nonneg_left (show |q.1| ≤ m from le_max_left _ _) (sub_nonneg.mpr hd.le)
    linarith [Real.add_one_le_exp ((d-a)*m)]
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hd),mul_assoc]
  refine (mul_le_mul (majorant_le ha q) hm (by positivity) (by positivity)).trans ?_
  rw [mul_assoc,← Real.exp_add,show a * max |q.1| |q.2| + (d-a)*m = d*m by unfold m;ring]
  exact mul_le_mul_of_nonneg_left (exp_le_majorant _ _) zero_le_two

theorem midpointWave_spacelike (ha : 0 ≤ a) (hd : a < d) (hz : 0 < z.re)
    (hs : |z.im| + |π-θ| ≤ a) (q : Lab) :
    ‖(midpointWave z θ q).im‖ ≤ 2/(d-a) * majorant d q * z.re := by
  let w := ((q.1:ℂ)*I)*z + (π-(θ:ℂ))*q.2
  have hi : w.im = q.1*z.re := by simp [w,mul_im]
  have hh : Real.exp w.re ≤ majorant a q := by
    rw [← norm_exp]
    exact midpointWave_bound (w := ↑θ) hs q
  change ‖(exp w).im‖ ≤ _
  rw [Real.norm_eq_abs,exp_im,hi,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul hh Real.abs_sin_le_abs (abs_nonneg _)
    ((Real.exp_pos _).le.trans hh)).trans ?_
  rw [abs_mul,abs_of_pos hz,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (majorant_momentum ha hd q) hz.le

theorem CylinderSpectrum.center_bound (h : CylinderSpectrum τ μ C b)
    (hp : ExponentialMoments μ Prod.fst) (ha : a ∈ Ioo 0 π) :
    ∃ A : ℝ, ∀ r : ℝ, 0 < r → ∀ q : Lab, |q.1| ≤ a → |q.2| ≤ a →
      ‖centerIm τ r q‖ ≤ A*r := by
  obtain ⟨d,had,hd⟩ := exists_between ha.2
  have ht : MidpointTails μ := ⟨hp,h.energy⟩
  let B (q : Lab) := 2/(d-a) * majorant d q
  have hi : Integrable B μ := (ht.majorant_integrable ⟨ha.1.trans had,hd⟩).const_mul _
  refine ⟨∫ q, B q ∂μ,fun r hr q hx hy => ?_⟩
  let w := translate (centerTime q.1 q.2) r
  let θ := centerAngle q.1 q.2
  have hw : w.re = r := by unfold w;rw [translate_re,ofReal_re]
  have hs : |w.im| + |π-θ| ≤ a := Thermal.center_bound hx hy r
  have hz : 0 < w.re := hw.symm ▸ hr
  have hI : Integrable (midpointWave w θ) μ := by
    refine (ht.majorant_integrable ha).mono' (by unfold midpointWave;fun_prop)
      (ae_of_all _ (midpointWave_bound hs))
  have he : ∫ p, (midpointWave w θ p).im ∂μ = (Thermal.midpoint μ w θ).im := integral_im hI
  rw [centerIm,h.continue_transfer hp hz (hs.trans_lt ha.2),← he,← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.mul_const r) (ae_of_all _ fun p => ?_)
  exact (midpointWave_spacelike ha.1.le had hz hs p).trans_eq (by rw [hw])

end Quench.Thermal
end

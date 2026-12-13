module

public import Quench.Thermal.PointBounds
public import Quench.Thermal.PointInverse
public import Quench.Thermal.TightDistance

/-!
# Uniform site reconstruction from an integral-norm error
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


theorem point_phase (hx : 0 < x) (hx' : 2*x < 1)
    (hi : Integrable (fun κ => profile x (κ,t))) (r a : ℝ) :
    (∫ κ, cos (r*κ-a) * profile x (κ,t)) = cos a * (2*π*pointProfile x (r,t)) := by
  let F (κ : ℝ) := cos (r*κ-a) * profile x (κ,t)
  have hf : Integrable F := hi.bdd_mul
    (show AEStronglyMeasurable (fun κ => cos (r*κ-a)) volume by fun_prop)
    (ae_of_all _ fun _ => abs_cos_le_one _)
  have he (κ : ℝ) : profile x (-κ,t) = profile x (κ,t) := by
    rw [(point_fourier hx (by linarith) (-κ) t).2,(point_fourier hx (by linarith) κ t).2]
    simp only [neg_mul,cos_neg]
  have hh : (∫ κ, F κ + F (-κ)) = 2 * cos a * (2*π*pointProfile x (r,t)) := by
    rw [← point_inverse hx hx' hi,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun κ => ?_)
    simp only [F,he,mul_neg,cos_sub,cos_neg,sin_neg]
    ring
  rw [integral_add hf hf.comp_neg,integral_neg_eq_self] at hh
  change (∫ κ, F κ) = _
  linarith

theorem point_error {Q z : ℝ} {G : ℝ → ℝ} (hx : 0 < x) (hx' : 2*x < 1)
    (hi : Integrable (fun κ => profile x (κ,t))) (hg : Integrable G) (hQ : 0 < Q)
    (hr : |r/(2*Q)| ≤ π/2)
    (he : (∫ κ, cos (r*κ-r/(2*Q)) * G κ) = sinc (r/(2*Q)) * (2*π*z)) :
    |z - pointProfile x (r,t)| ≤
      ((∫ κ, |G κ - profile x (κ,t)|) + π*Q⁻¹)/4 := by
  let a := r/(2*Q)
  let P := pointProfile x (r,t)
  have h := test_error hg hi (g := fun κ => cos (r*κ-a)) (by fun_prop)
    (fun _ => abs_cos_le_one _)
  rw [point_phase hx hx' hi,show (∫ κ, cos (r*κ-a) * G κ) = _ from he] at h
  have hb : |(cos a - sinc a)*(2*π*P)| ≤ π*Q⁻¹ := by
    have hp : 0 < P := point_pos hx hx' _
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π*P),abs_sub_comm]
    refine (mul_le_mul_of_nonneg_right (sinc_cos hr) (by positivity)).trans ?_
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*Q)]
    have hu : |r| * P ≤ 1 := point_distance hx hx' r t
    field_simp
    exact hu
  have hl : 4 ≤ sinc a * (2*π) := by
    have hh := (div_le_iff₀ pi_pos).mp (sinc_lower hr)
    dsimp only [a]
    linarith
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
  refine (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg (by linarith : 0 ≤ sinc a * (2*π)),← abs_mul]
  have he' : sinc a * (2*π)*(z-P) =
      (sinc a*(2*π*z)-cos a*(2*π*P)) + (cos a-sinc a)*(2*π*P) := by ring
  change |sinc a * (2*π)*(z-P)| ≤ _
  rw [he']
  exact (abs_add_le _ _).trans (add_le_add h hb)

end Quench.Thermal
end

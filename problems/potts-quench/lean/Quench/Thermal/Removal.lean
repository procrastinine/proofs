module

public import Quench.Thermal.Cluster
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Removing singularities using bounds off the imaginary axis

A polynomial factor vanishes at the points of a circle that meet the
imaginary axis. On the circle its modulus is exactly twice the radius
times the absolute real part. Multiplication by its square allows the
maximum principle to control the function even at centers on the axis.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex Metric Asymptotics
open scoped ComplexConjugate

namespace Quench.Thermal

def shield (z : ℂ) (r : ℝ) (w : ℂ) := (w-z)^2 + 2 * ↑z.re * (w-z) + ↑(r^2)

variable {z c : ℂ} {r B : ℝ} {F : ℂ → ℂ}

theorem shield_center (z : ℂ) (r : ℝ) : ‖shield z r z‖ = r^2 := by
  simp only [shield,sub_self,pow_two,mul_zero,zero_add,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_self_nonneg r)]

theorem shield_sphere {w : ℂ} (hw : w ∈ sphere z r) :
    ‖shield z r w‖ = 2 * |w.re| * r := by
  have h := mem_sphere_iff_norm.mp hw
  have h₁ : (↑(r^2) : ℂ) = (w-z)*conj (w-z) := by
    rw [Complex.mul_conj,normSq_eq_norm_sq,h]
  have he : shield z r w = (↑(2 * w.re):ℂ) * (w-z) := by
    rw [shield,h₁,← Complex.add_conj]
    have h₂ := Complex.add_conj z
    rw [ofReal_mul,ofReal_ofNat] at h₂
    rw [← h₂,map_sub]
    ring
  rw [he,norm_mul,norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos zero_lt_two,h]

theorem axis_maximum (hr : 0 < r) (hd : DifferentiableOn ℂ F (closedBall z r))
    (hb : ∀ w ∈ sphere z r, ‖F w‖ * |w.re|^2 ≤ B) :
    ‖F z‖ * r^2 ≤ 4*B := by
  let G (w : ℂ) := F w * shield z r w ^ 2
  have hg : DifferentiableOn ℂ G (closedBall z r) :=
    hd.mul (show DifferentiableOn ℂ (fun w => shield z r w ^ 2) _ by unfold shield;fun_prop)
  have hu (w : ℂ) (hw : w ∈ frontier (ball z r)) : ‖G w‖ ≤ 4*B*r^2 := by
    rw [frontier_ball z hr.ne'] at hw
    rw [show G w = F w * shield z r w ^ 2 by rfl,norm_mul,norm_pow,shield_sphere hw]
    calc
      _ = 4*(‖F w‖*|w.re|^2)*r^2 := by ring
      _ ≤ _ := by gcongr;exact hb w hw
  have hp := norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.diffContOnCl_ball (Subset.refl _)) hu (subset_closure (mem_ball_self hr))
  simp only [G,norm_mul,norm_pow,shield_center] at hp
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  exact (show ‖F z‖ * r^2 * r^2 = ‖F z‖ * (r^2)^2 by ring).le.trans hp

theorem axis_littleO (hd : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ F z)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ w in 𝓝[≠] c, ‖F w‖ * |w.re|^2 ≤ ε * dist w c) :
    F =o[𝓝[≠] c] (fun z => (z-c)⁻¹) := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hd.and (hb (ε/24) (by positivity))))
  rw [eventually_nhdsWithin_iff,Metric.eventually_nhds_iff]
  refine ⟨δ/2,half_pos hδ,fun z hz hzc => ?_⟩
  have hp := dist_pos.mpr (show z ≠ c from hzc)
  let R := dist z c / 2
  have hr : 0 < R := half_pos hp
  have he : dist z c = 2*R := by unfold R;ring
  have hw (w) (hw : w ∈ closedBall z R) : dist w c ≤ 3*R ∧ w ≠ c := by
    rw [mem_closedBall] at hw
    refine ⟨by linarith [dist_triangle w z c],fun h => ?_⟩
    subst w
    rw [dist_comm] at hw
    linarith
  have hk (w) (h' : w ∈ closedBall z R) :=
    h (y := w) (by linarith [(hw w h').1]) (hw w h').2
  have hd' : DifferentiableOn ℂ F (closedBall z R) :=
    fun w h' => (hk w h').1.differentiableWithinAt
  have hb' (w) (hs : w ∈ sphere z R) : ‖F w‖ * |w.re|^2 ≤ ε/24 * (3*R) := by
    have h' := sphere_subset_closedBall hs
    exact (hk w h').2.trans (mul_le_mul_of_nonneg_left (hw w h').1 (by positivity))
  have hh := axis_maximum hr hd' hb'
  rw [norm_inv,← dist_eq_norm,← div_eq_mul_inv,le_div_iff₀ hp,he]
  apply le_of_mul_le_mul_right _ hr
  linarith

theorem axis_removal (hd : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ F z)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ w in 𝓝[≠] c, ‖F w‖ * |w.re|^2 ≤ ε * dist w c) :
    AnalyticAt ℂ (Function.update F c ((𝓝[≠] c).limUnder F)) c := by
  have h₀ : (fun _ : ℂ => F c) =o[𝓝[≠] c] (fun z => (z-c)⁻¹) := by
    rw [isLittleO_iff_tendsto' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp [sub_ne_zero.mpr (show z ≠ c from hz)])]
    simpa [div_inv_eq_mul] using
      ((((continuous_id'.tendsto c).sub_const c).const_mul (F c)).mono_left nhdsWithin_le_nhds)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hd)
  have hh := differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds c hδ)
    (fun z hz => (h (mem_ball.mp hz.1) hz.2).differentiableWithinAt)
    ((axis_littleO hd hb).sub h₀)
  exact hh.analyticAt (ball_mem_nhds c hδ)

end Quench.Thermal
end

import Kpz.YangianCorrected.Polar
import Kpz.YangianCorrected.Schedule
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Unitary analytic matrices from formal agreement

For a bounded analytic pair that is formally inverse through the
truncation order, the corrected pair is exactly inverse on a smaller
disc. The correction has the same vanishing Taylor coefficients as
the original defect.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Polar

open Metric Filter Topology Asymptotics Doublet

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]
  {s p : ℕ} {b K : ℝ} {F : ℂ → A × A}

structure Trial (F : ℂ → A × A) (b K : ℝ) (p s : ℕ) : Prop where
  radius : 0 < b
  size : 0 < s
  initial : F 0 = (1,1)
  analytic : DifferentiableOn ℂ F (ball 0 b)
  bound : ∀ z : ℂ, ‖z‖ < b → ‖F z‖ ≤ K
  jets : (fun z => delta (F z)) =o[𝓝 0] (fun z : ℂ => ‖z‖ ^ order p s)

theorem Trial.cost (h : Trial F b K p s) (z : ℂ) (hz : ‖z‖ ≤ b/2) :
    ‖delta (F z)‖ ≤ (K^2+1) / (s:ℝ)^p := by
  have hd : DifferentiableOn ℂ (fun x => delta (F x)) (ball 0 b) :=
    (h.analytic.fst.mul h.analytic.snd).sub_const 1
  have h₀ : delta (F 0) = 0 := by simp [h.initial,delta]
  refine small_defect h.radius (by positivity) h.size hd h₀ ?_ h.jets hz
  intro x hx
  have hb := h.bound x hx
  rw [delta,pow_two]
  exact (norm_sub_le ..).trans (add_le_add ((norm_mul_le ..).trans
    (mul_le_mul ((norm_fst_le _).trans hb) ((norm_snd_le _).trans hb)
      (norm_nonneg _) ((norm_nonneg _).trans hb))) norm_one.le)

theorem Trial.enough (h : Trial F b K p s) (hs : 2 * (K^2+1) ≤ (s:ℝ)^p)
    (z : ℂ) (hz : ‖z‖ ≤ b/2) : ‖delta (F z)‖ ≤ 1/2 := by
  have ht := h.size
  exact (h.cost z hz).trans ((div_le_iff₀ (by positivity)).mpr (by linarith))

variable [CompleteSpace A]

theorem Trial.normalized (h : Trial F b K p s) (hs : 2 * (K^2+1) ≤ (s:ℝ)^p) :
    DifferentiableOn ℂ (fun z => normalize (F z)) (ball 0 (b/2)) ∧
    (∀ z : ℂ, ‖z‖ ≤ b/2 → (normalize (F z)).1 * (normalize (F z)).2 = 1 ∧
      ‖normalize (F z) - F z‖ ≤ 2*K*(K^2+1)/(s:ℝ)^p) ∧
    (fun z => normalize (F z) - F z) =o[𝓝 0] (fun z : ℂ => ‖z‖ ^ order p s) := by
  have hb := h.radius
  have hk (z : ℂ) (hz : ‖z‖ ≤ b/2) := h.bound z (show ‖z‖ < b by linarith)
  have he (z : ℂ) (hz : ‖z‖ ≤ b/2) : ‖normalize (F z) - F z‖ ≤ 2*K*‖delta (F z)‖ :=
    (correction (h.enough hs z hz)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hk z hz) (by norm_num)) (norm_nonneg _))
  refine ⟨?_,?_,?_⟩
  · apply differentiable (B:=K) isOpen_ball
    · exact h.analytic.mono (ball_subset_ball (by linarith))
    · intro z hz
      rw [mem_ball,dist_zero_right] at hz
      exact h.enough hs z hz.le
    · intro z hz
      rw [mem_ball,dist_zero_right] at hz
      exact hk z hz.le
  · intro z hz
    have hk₀ := (norm_nonneg _).trans (hk z hz)
    exact ⟨inverse (h.enough hs z hz), (he z hz).trans
      ((mul_le_mul_of_nonneg_left (h.cost z hz) (by positivity)).trans_eq (by ring))⟩
  · refine IsBigO.trans_isLittleO (g:=fun z => delta (F z)) ?_ h.jets
    refine isBigO_iff.mpr ⟨2*K,?_⟩
    filter_upwards [ball_mem_nhds (0:ℂ) (by positivity : 0 < b/2)] with z hz
    rw [mem_ball,dist_zero_right] at hz
    exact he z hz.le

end Polar
end Kpz.Yangian.Corrected

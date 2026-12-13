module

public import Kpz.Profile.WaveSchurSeries
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Normal convergence of a two-variable holomorphic series
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Kpz.Profile.Schur.ComplexKernel


section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

theorem derivative_sum {p : V} {F : ℕ → V → W} {u : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hu : Summable u)
    (hf : ∀ n y, y ∈ ball p r → DifferentiableAt ℂ (F n) y)
    (hb : ∀ n y, y ∈ ball p r → ‖F n y‖ ≤ u n) :
    ∀ y ∈ ball p (r/2),
      HasFDerivAt (fun z => ∑' n, F n z) (∑' n, fderiv ℂ (F n) y) y ∧
      ∀ n, ‖fderiv ℂ (F n) y‖ ≤ (u n + u n) / (r/2) := by
  let s := r/2
  have hs : 0 < s := by unfold s; positivity
  have sub (y : V) (hy : y ∈ ball p s) : ball y s ⊆ ball p r := by
    rw [mem_ball] at hy
    intro z hz
    rw [mem_ball] at hz ⊢
    unfold s at hy hz
    linarith [dist_triangle z y p]
  have dif (n : ℕ) (y : V) (hy : y ∈ ball p s) : DifferentiableAt ℂ (F n) y :=
    hf n y (sub y hy (mem_ball_self hs))
  have hd (n : ℕ) (y : V) (hy : y ∈ ball p s) :
      ‖fderiv ℂ (F n) y‖ ≤ (u n + u n) / s := by
    refine Complex.norm_fderiv_le_div_of_mapsTo_ball
      (fun z hz => (hf n z (sub y hy hz)).differentiableWithinAt) ?_ hs
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans
      (add_le_add (hb n z (sub y hy hz)) (hb n y (sub y hy (mem_ball_self hs))))
  have hv : Summable (fun i => (u i + u i) / s) := (hu.add hu).div_const s
  have hw : Summable (fun n => F n p) := .of_norm_bounded hu (fun n => hb n p (mem_ball_self hr))
  intro y hy
  exact ⟨hasFDerivAt_tsum_of_isPreconnected (f:=F) (f':=fun n => fderiv ℂ (F n)) hv
    isOpen_ball (convex_ball p s).isPreconnected (fun n y hy => (dif n y hy).hasFDerivAt)
      hd (mem_ball_self hs) hw hy, fun n => hd n y hy⟩

theorem smooth_sum {p : V} {F : ℕ → V → W} {u : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hu : Summable u)
    (hf : ∀ n y, y ∈ ball p r → ContDiffAt ℂ 2 (F n) y)
    (hb : ∀ n y, y ∈ ball p r → ‖F n y‖ ≤ u n) :
    DifferentiableAt ℂ (fun y => ∑' n, F n y) p ∧
    DifferentiableAt ℂ (fderiv ℂ (fun y => ∑' n, F n y)) p := by
  have hs : 0 < r/2 := by positivity
  have h₁ := derivative_sum hr hu
    (fun n y hy => (hf n y hy).differentiableAt two_ne_zero) hb
  have h₂ := derivative_sum (p:=p) (F:=fun n => fderiv ℂ (F n)) hs ((hu.add hu).div_const (r/2))
    (fun n y hy => ((hf n y (ball_subset_ball (by linarith) hy)).fderiv_right
      (m:=1) (by norm_num)).differentiableAt one_ne_zero)
    (fun n y hy => (h₁ y hy).2 n)
  refine ⟨(h₁ p (mem_ball_self hs)).1.differentiableAt,
    (h₂ p (mem_ball_self (by positivity))).1.differentiableAt.congr_of_eventuallyEq ?_⟩
  filter_upwards [ball_mem_nhds p hs] with y hy
  exact (h₁ y hy).1.fderiv

end

def domain : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0}

lemma annular {p : ℂ × ℂ} (hp : p ∈ domain) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ r : ℝ, 0 < r ∧ ball p r ⊆ domain ∩ (annulus R ×ˢ annulus R) := by
  let R := 1 + ‖p.1‖ + ‖p.2‖ + ‖p.1⁻¹‖ + ‖p.2⁻¹‖
  have hr : 1 ≤ R := by
    unfold R
    linarith [norm_nonneg p.1,norm_nonneg p.2,norm_nonneg (p.1⁻¹),norm_nonneg (p.2⁻¹)]
  have h : domain ∩ (annulus R ×ˢ annulus R) ∈ 𝓝 p := by
    have h₁ : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.1 ≠ 0 := continuousAt_fst.eventually_ne hp.1
    have h₂ : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.2 ≠ 0 := continuousAt_snd.eventually_ne hp.2
    have hs (f : ℂ × ℂ → ℂ) (hc : ContinuousAt f p) (he : ‖f p‖ < R) :
        ∀ᶠ q in 𝓝 p, ‖f q‖ < R := hc.norm.eventually (gt_mem_nhds he)
    have hF : ‖p.1‖ < R ∧ ‖p.2‖ < R ∧ ‖p.1⁻¹‖ < R ∧ ‖p.2⁻¹‖ < R := by
      unfold R
      refine ⟨?_,?_,?_,?_⟩ <;>
        linarith [norm_nonneg p.1,norm_nonneg p.2,norm_nonneg (p.1⁻¹),norm_nonneg (p.2⁻¹)]
    filter_upwards [h₁,h₂,hs _ continuousAt_fst hF.1,hs _ continuousAt_snd hF.2.1,
      hs _ (continuousAt_fst.inv₀ hp.1) hF.2.2.1,
      hs _ (continuousAt_snd.inv₀ hp.2) hF.2.2.2] with q hq ht h3 h4 h5 h6
    exact ⟨⟨hq,ht⟩,⟨h3.le,h5.le⟩,⟨h4.le,h6.le⟩⟩
  exact ⟨R,hr,Metric.mem_nhds_iff.mp h⟩

end Kpz.Profile.Schur.ComplexKernel

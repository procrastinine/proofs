import Kpz.ThermalTransport.BufferLimit

/-!
# Convergence against a fixed physical test

Uniform approximation of the full sweep in the finite product norm
identifies its limit against every fixed test in the state with the
incoming endpoint term. Cauchy–Schwarz costs only the standard
deviation of this fixed test, which remains bounded.
-/

noncomputable section
open Matrix Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace

namespace Kpz.ThermalTransport
open Auxiliary

section General

variable {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ)
    (β : ℝ) (A B D : Matrix ι ι ℂ)

theorem covariance_sub_right :
    covariance H A (B-D) β = covariance H A B β - covariance H A D β := by
  simp only [covariance,connected,gibbs_sub,mul_sub]
  ring

theorem deviation_cauchy [Nonempty ι] (hH : Hᴴ = H) :
    ‖covariance H A B β‖ ≤ deviation H β A * deviation H β B := by
  rw [deviation,deviation,← Real.sqrt_mul (covariance_nonneg _ _ _ hH)]
  apply Real.le_sqrt_of_sq_le
  rw [centered_pair H A B β hH,centered_pair H A A β hH,centered_pair H B B β hH]
  exact gibbs_cauchy _ _ _ _ hH

end General

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {R : Gate α d}
    {W : ∀ n : ℕ, Joint α d (edges n+1)} {v : ℕ → Loc d}

theorem LocalApproximation.pair_limit (h : LocalApproximation η β W v)
    (T : Train η R) (G : GibbsLimit η β) {y : G.form.H}
    (hy : Tendsto (fun m => G.form.embed (v m)) atTop (𝓝 y)) (w : Loc d) :
    Tendsto (fun n => covariance (T.energy false n) (siteBox α n w) (W n) β)
      atTop (𝓝 ⟪G.form.embed w,y⟫_ℂ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := ‖G.form.embed w‖+1
  have hp : 0 < M := by unfold M; positivity
  have h₁ : Tendsto (fun m => G.Q w (v m)) atTop (𝓝 ⟪G.form.embed w,y⟫_ℂ) := by
    simp_rw [← G.inner_embed]
    exact tendsto_const_nhds.inner hy
  obtain ⟨m,hm,hm'⟩ := ((h.deviation_bound T (ε/3/M) (by positivity)).and
    (Metric.tendsto_nhds.1 h₁ (ε/3) (by positivity))).exists
  have h₂ : Tendsto (fun n => covariance (T.energy false n) (siteBox α n w)
      (siteBox α n (v m)) β) atTop (𝓝 (G.Q w (v m))) :=
    G.perturbed_covariance false (X := fun n => T.C (edges n) false)
      (fun n => T.local_term _ false) w (v m)
  have h₃ : ∀ᶠ n in atTop, deviation (T.energy false n) β (siteBox α n w) < M :=
    (T.tendsto_deviation G false w).eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [hm,Metric.tendsto_nhds.1 h₂ (ε/3) (by positivity),h₃] with n hn hn' hM
  have he : dist (covariance (T.energy false n) (siteBox α n w) (W n) β)
      (covariance (T.energy false n) (siteBox α n w) (siteBox α n (v m)) β) ≤ ε/3 := by
    rw [dist_eq_norm,← covariance_sub_right]
    refine (deviation_cauchy _ _ _ _ (T.energy_herm _ _)).trans ?_
    exact (mul_le_mul hM.le hn (Real.sqrt_nonneg _) hp.le).trans_eq
      (mul_div_cancel₀ _ hp.ne')
  exact (dist_triangle _ _ _).trans_lt
    ((add_le_add he (dist_triangle _ (G.Q w (v m)) _)).trans_lt (by linarith))

theorem Buffered.pair_limit (h : Buffered η β R) (T : Train η R)
    {G : GibbsLimit η β} (A : G.Row R) (v w : Loc d) :
    Tendsto (fun n => covariance (T.energy false n) (siteBox α n w) (fullSweep R v n) β)
      atTop (𝓝 ⟪G.form.embed w,A.op (G.form.embed v)⟫_ℂ) :=
  (h v).pair_limit T G (A.finite_limit v) w

end Kpz.ThermalTransport

module

public import Quench.Thermal.AngleLimit

/-!
# Interior angular regularity uniform over all spatial frequencies

The positive energy estimate at the origin controls a difference
quotient at every real separation. Thus convergence on angular packets
gives pointwise convergence throughout the interior of the circle.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real ContDiff

namespace Quench.Thermal

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
    {N : ℕ → ℝ} {A c b r a d θ t : ℝ} {ρ : ℕ → Measure Transfer} {τ : Measure Transfer}

private theorem exp_difference {u v z : ℝ} (hu : u ≤ z) :
    Real.exp u - Real.exp v ≤ |u-v| * Real.exp z := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (v-u)) (Real.exp_pos u).le
  rw [← Real.exp_add,sub_add_cancel] at hh
  refine le_trans (b := (u-v) * Real.exp u) (by linarith)
    ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (abs_nonneg _)))

theorem energyFactor_difference (hθ : |π-θ| ≤ d) (ht : |π-t| ≤ d) (hd : d < a) (q : Lab) :
    |energyFactor (π-t) q - energyFactor (π-θ) q| ≤
      |t-θ| * (1+(a-d)⁻¹) * energyWeight a q := by
  have hl := Real.exp_le_exp.mp (energyFactor_le ht q)
  have hr := Real.exp_le_exp.mp (energyFactor_le hθ q)
  have he : |energyFactor (π-t) q - energyFactor (π-θ) q| ≤
      |(π-t)*q.2-(π-θ)*q.2| * Real.exp (d*|q.2|) :=
    abs_sub_le_iff.mpr ⟨exp_difference hl,by rw [abs_sub_comm];exact exp_difference hr⟩
  refine he.trans ?_
  rw [← sub_mul,show π-t-(π-θ) = θ-t by ring,abs_mul,abs_sub_comm,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (Real.exp_pos _).le).trans (damped_linear hd (abs_nonneg q.2))

theorem Chain.angle_difference (h : Chain ν σ N A c b) (i : ℕ) (r : ℝ)
    (ha : a ∈ Ioo 0 π) (hd : d < a) (hθ : |π-θ| ≤ d) (ht : |π-t| ≤ d) :
    dist (midpoint (ν i) r t) (midpoint (ν i) r θ) ≤
      |t-θ| * (1+(a-d)⁻¹) * energyCap A b a := by
  have hh (u : ℝ) (hu : |π-u| ≤ d) : Integrable (midpointWave r u) (ν i) := by
    refine (h.energy i ha).1.mono' (by unfold midpointWave;fun_prop) (ae_of_all _ fun q => ?_)
    rw [midpointWave_energy]
    exact energyFactor_le (hu.trans hd.le) _
  rw [dist_eq_norm,midpoint,midpoint,← integral_sub (hh t ht) (hh θ hθ)]
  refine (norm_integral_le_of_norm_le ((h.energy i ha).1.const_mul (|t-θ| * (1+(a-d)⁻¹)))
    (ae_of_all _ fun q => ?_)).trans ?_
  · simp only [midpointWave_factor,← mul_sub,← ofReal_sub,norm_mul,norm_wave,one_mul,norm_real]
    exact energyFactor_difference hθ ht hd q
  rw [integral_const_mul]
  have := sub_pos.mpr hd
  exact mul_le_mul_of_nonneg_left (h.energy i ha).2 (by positivity)

theorem Chain.angle_uniform (h : Chain ν σ N A c b) (hθ : θ ∈ Ioo 0 (2*π))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 θ, ∀ i, ∀ r : ℝ, dist (midpoint (ν i) r t) (midpoint (ν i) r θ) ≤ ε := by
  obtain ⟨a,ha,hθ'⟩ := angle_margin hθ
  obtain ⟨d,hd,hd'⟩ := exists_between hθ'
  have hc : Continuous (fun t => |t-θ| * (1+(a-d)⁻¹) * energyCap A b a) := by fun_prop
  have hh := (hc.tendsto θ).eventually (gt_mem_nhds (by simpa using hε :
    |θ-θ| * (1+(a-d)⁻¹) * energyCap A b a < ε))
  have hv : Continuous (fun t => |π-t|) := by fun_prop
  filter_upwards [hh,(hv.tendsto θ).eventually (gt_mem_nhds hd)] with t ht hu
  exact fun i r => (h.angle_difference i r ha hd' hd.le hu.le).trans ht.le

theorem bump_distance {ε : ℝ} {F : ℝ → ℂ} (hf : Measurable F)
    (ψ : ContDiffBump θ) (he : ∀ t ∈ tsupport (ψ.normed volume), dist (F t) (F θ) ≤ ε) :
    dist (∫ t, F t * ↑(ψ.normed volume t)) (F θ) ≤ ε := by
  let g := ψ.normed volume
  have hi : Integrable g := ψ.integrable_normed
  have hm : ∫ t, g t = 1 := ψ.integral_normed
  have hb (t : ℝ) : ‖(F t - F θ) * ↑(g t)‖ ≤ ε * g t := by
    by_cases hg : g t = 0
    · simp [hg]
    rw [norm_mul,← dist_eq_norm,norm_real,Real.norm_of_nonneg (ψ.nonneg_normed _)]
    exact mul_le_mul_of_nonneg_right (he t (subset_closure hg)) (ψ.nonneg_normed _)
  have hj : Integrable (fun t => (F t - F θ) * ↑(g t)) :=
    (hi.const_mul ε).mono' ((hf.aestronglyMeasurable.sub aestronglyMeasurable_const).mul hi.ofReal.aestronglyMeasurable)
      (ae_of_all _ hb)
  have hgi : Integrable (fun t => (g t:ℂ)) := hi.ofReal
  have hh := integral_add hj (hgi.const_mul (F θ))
  conv_lhs at hh => simp only [sub_mul,sub_add_cancel]
  rw [integral_const_mul,integral_complex_ofReal,hm,ofReal_one,mul_one] at hh
  rw [dist_eq_norm,show (∫ t, F t * ↑(ψ.normed volume t)) = _ from hh,add_sub_cancel_right]
  refine (norm_integral_le_of_norm_le (hi.const_mul ε) (ae_of_all _ hb)).trans_eq ?_
  rw [integral_const_mul,hm,mul_one]

theorem Expansion.point_value (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    [IsFiniteMeasureOnCompacts τ] (hl : CompactLimit ρ atTop τ) (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 (2*π)) :
    Tendsto (fun i => midpoint (ν i) (sitePoint (N i) r) θ) atTop
      (𝓝 (spatial τ θ r)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc := (e.limit_growth h hl).spatial_continuous hr
  have hh := (hc.tendsto θ).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε/4))
  have hd := (h.angle_uniform hθ (by positivity : 0 < ε/4)).and
    (hh.and (show ∀ᶠ t in 𝓝 θ, t ∈ Ioo 0 (2*π) from isOpen_Ioo.mem_nhds hθ))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hd
  let ψ : ContDiffBump θ := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let g := ψ.normed volume
  have hv : tsupport g ⊆ Metric.closedBall θ δ := by
    rw [show tsupport g = _ from ψ.tsupport_normed_eq]
  have hg : tsupport g ⊆ Ioo 0 (2*π) := fun _ ht => (hδ' (hv ht)).2.2
  have h₁ := e.angle_limit h hl hr ψ.contDiff_normed ψ.hasCompactSupport_normed hg
  have h₂ := bump_distance hc.measurable ψ
    (ε := ε/4) (fun _ ht => (Metric.mem_ball.mp (hδ' (hv ht)).2.1).le)
  filter_upwards [Metric.tendsto_nhds.mp h₁ (ε/4) (by positivity)] with i hi
  have _ := (h.moments i).finite
  have hm : Measurable (fun t : ℝ => midpoint (ν i) (sitePoint (N i) r) t) := by
    have hs : StronglyMeasurable (fun q : ℝ × Lab => midpointWave (sitePoint (N i) r) q.1 q.2) := by
      unfold midpointWave
      fun_prop
    exact (hs.integral_prod_right' (ν := ν i)).measurable
  have h₃ := bump_distance hm ψ (ε := ε/4) (fun _ ht => (hδ' (hv ht)).1 i _)
  rw [dist_comm] at h₃
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt h₃ hi) h₂).trans
      (by linarith))

end Quench.Thermal
end

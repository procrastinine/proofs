module

public import Kpz.Profile.WaveUniformGap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
The two-frequency test uses the order of vanishing at the origin. For a
nonzero analytic germ, the ratio at two scales determines this order.
Consequently a local change of variable that respects a dilation on a
sequence accumulating at zero must be linear.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Kpz.Profile.UniformColour

/-- Write a nonzero analytic germ as a power times a unit. -/
structure Factor (f : ℝ → ℝ) (n : ℕ) (g : ℝ → ℝ) : Prop where
  analytic : AnalyticAt ℝ g 0
  nz : g 0 ≠ 0
  factor : ∀ᶠ x in 𝓝 0, f x = x^n * g x

variable {f g : ℝ → ℝ} {n : ℕ} {b : ℝ}

theorem factor_of_not_zero (hf : AnalyticAt ℝ f 0) (hn : ¬∀ᶠ x in 𝓝 0, f x = 0) :
    ∃ n g, Factor f n g := by
  obtain ⟨n, g, hg, hg', he⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  exact ⟨n, g, hg, hg', by simpa only [sub_zero, smul_eq_mul] using he⟩

theorem Factor.nonzero (h : Factor f n g) : ∀ᶠ x in 𝓝[>] 0, f x ≠ 0 := by
  filter_upwards [eventually_mem_nhdsWithin,
    h.factor.filter_mono nhdsWithin_le_nhds,
    (h.analytic.continuousAt.tendsto.eventually_ne h.nz).filter_mono nhdsWithin_le_nhds]
    with x hx he hg
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (ne_of_gt hx)) hg

theorem Factor.ratio (h : Factor f n g) (b : ℝ) :
    Tendsto (fun x => f (b*x) / f x) (𝓝[>] 0) (𝓝 (b^n)) := by
  have hx : Tendsto (fun x : ℝ => b*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      (((continuous_const (y := b)).mul continuous_id).tendsto (0:ℝ)))
  have h₁ := h.analytic.continuousAt.tendsto.comp hx
  have h₂ := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
    h.analytic.continuousAt.tendsto
  have hh := (h₁.div h₂ h.nz).const_mul (b^n)
  rw [div_self h.nz, mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, hx.eventually h.factor,
    h.factor.filter_mono nhdsWithin_le_nhds, h₂.eventually_ne h.nz] with x h0 hq hw hne
  have hx' : 0 < x := h0
  simp only [Pi.div_apply, Function.comp_apply, hq, hw, mul_pow]
  field_simp

theorem scaling_rigidity (hf : AnalyticAt ℝ f 0) (hb : 1 < b)
    (h : ∃ᶠ x in 𝓝[>] 0, f (b*x) = b*f x) :
    ∀ᶠ x in 𝓝 0, f x = deriv f 0 * x := by
  let φ := fun x => f x - deriv f 0 * x
  have hφ : AnalyticAt ℝ φ 0 := hf.sub (analyticAt_const.mul analyticAt_id)
  have hd : HasDerivAt φ 0 0 := by
    have hm := (hasDerivAt_id' (0:ℝ)).const_mul (deriv f 0)
    rw [mul_one] at hm
    simpa only [sub_self] using! hf.differentiableAt.hasDerivAt.sub hm
  suffices ∀ᶠ x in 𝓝 0, φ x = 0 from this.mono (fun x hx => sub_eq_zero.mp hx)
  by_contra hne
  obtain ⟨n, g, hg⟩ := factor_of_not_zero hφ hne
  have hpow : b^n = b := by
    refine tendsto_nhds_unique_of_frequently_eq (hg.ratio b) tendsto_const_nhds ?_
    refine (h.and_eventually hg.nonzero).mono ?_
    rintro x ⟨he, hx⟩
    have he' : φ (b*x) = b * φ x := by dsimp [φ]; rw [he]; ring
    rw [he', mul_div_cancel_right₀ _ hx]
  have hn : n = 1 := (pow_right_strictMono₀ hb).injective (by simpa using hpow)
  have he : φ =ᶠ[𝓝 0] fun x => x * g x := by
    simpa only [hn, pow_one] using! hg.factor
  have hh := (hasDerivAt_id' (0:ℝ)).mul hg.analytic.differentiableAt.hasDerivAt
  rw [one_mul, zero_mul, add_zero] at hh
  exact hg.nz ((hh.congr_of_eventuallyEq he).unique hd)

/-- A real-analytic function positive to the right of its zero admits a
locally analytic root with positive derivative. Its order need not be two. -/
theorem Factor.root (h : Factor f n g) (hz : f 0 = 0)
    (hp : ∀ᶠ x in 𝓝[>] 0, 0 < f x) :
    n ≠ 0 ∧ ∃ r : ℝ → ℝ, AnalyticAt ℝ r 0 ∧ r 0 = 0 ∧ 0 < deriv r 0 ∧
      ∀ᶠ x in 𝓝[>] 0, 0 < r x ∧ f x = (r x)^n := by
  have hn : n ≠ 0 := by
    rintro rfl
    have he := h.factor.self_of_nhds
    rw [hz, pow_zero, one_mul] at he
    exact h.nz he.symm
  have hg : 0 < g 0 := by
    refine lt_of_le_of_ne ?_ h.nz.symm
    refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      h.analytic.continuousAt.tendsto) ?_
    filter_upwards [eventually_mem_nhdsWithin, hp,
      h.factor.filter_mono nhdsWithin_le_nhds] with x hx hx' he
    rw [he] at hx'
    exact (pos_of_mul_pos_right hx' (pow_nonneg (le_of_lt hx) n)).le
  let u := fun x => exp (log (g x) / n)
  have hu : AnalyticAt ℝ u 0 := ((h.analytic.log hg).div_const (c := (n:ℝ))).rexp
  refine ⟨hn, fun x => x * u x, analyticAt_id.mul hu, zero_mul _, ?_, ?_⟩
  · have hd := (hasDerivAt_id' (0:ℝ)).mul hu.differentiableAt.hasDerivAt
    rw [one_mul, zero_mul, add_zero] at hd
    exact hd.deriv.symm ▸ exp_pos _
  · filter_upwards [eventually_mem_nhdsWithin, h.factor.filter_mono nhdsWithin_le_nhds,
      (h.analytic.continuousAt.tendsto.eventually_const_lt hg).filter_mono nhdsWithin_le_nhds]
      with x hx he hg'
    refine ⟨mul_pos hx (exp_pos _), ?_⟩
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    dsimp [u]
    rw [he, mul_pow, ← exp_nat_mul, mul_div_cancel₀ _ hn', exp_log hg']

end Kpz.Profile.UniformColour

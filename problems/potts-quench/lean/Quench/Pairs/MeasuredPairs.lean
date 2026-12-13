module

public import Quench.Pairs.SpinPairs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

/-!
# From raw measurements to the energy scaling law

The finite-size input is a relative bound on a covariance of two
pairs. Scales are parametrized by their logarithms so a rounded
lattice separation is a function of a real variable throughout.

The error may vanish arbitrarily slowly. Fixed ratios of distances
range over compact subsets, with no prescribed rate in the convergence
of the four-point functions.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Scales

open Real

/-- A multiplicative error in an interval about one transfers to the
log of the square root with no increase in the allowed error. -/
theorem half_log_error {x ε : ℝ} (h : |x-1| ≤ ε) (hs : ε ≤ 1/2) :
    0 < x ∧ |log x| ≤ 2*ε := by
  have he := (abs_nonneg _).trans h
  rw [abs_le] at h
  have hx : 1/2 ≤ x := by linarith
  have hx' : 0 < x := by linarith
  refine ⟨hx',abs_le.mpr ⟨?_,?_⟩⟩
  · have hi := log_le_sub_one_of_pos (inv_pos.mpr hx')
    rw [log_inv] at hi
    have h' : x⁻¹ ≤ 2*ε + 1 := by
      rw [inv_eq_one_div, div_le_iff₀ hx']
      nlinarith [mul_le_mul_of_nonneg_left hx he]
    linarith
  · linarith [log_le_sub_one_of_pos hx']

def Ratios (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ t, Tendsto (fun z : ℝ × ℝ ↦ f (z.1 + z.2) / f z.1) (scales t) (𝓝 (exp (c*t)))

theorem ratios_iff {f : ℝ → ℝ} {c : ℝ} (hf : ∀ᶠ s in atTop, 0 < f s) :
    Ratios f c ↔ ∀ t, Increment (log ∘ f) t (c*t) := by
  unfold Ratios Increment
  refine forall_congr' fun t ↦ ?_
  have h₁ : Tendsto Prod.fst (scales t) atTop := tendsto_fst
  have h₂ := h₁.atTop_add (tendsto_snd (g := 𝓝 t))
  constructor
  · intro h
    have hx := h.log (exp_pos _).ne'
    rw [log_exp] at hx
    apply hx.congr'
    filter_upwards [h₁.eventually hf, h₂.eventually hf] with z hz hz'
    exact log_div hz'.ne' hz.ne'
  · intro h
    apply h.rexp.congr'
    filter_upwards [h₁.eventually hf, h₂.eventually hf] with z hz hz'
    simp only [Function.comp_apply, exp_sub, exp_log hz, exp_log hz']

/-- At log distance s, the short separation has log distance s − d.
The pair covariance has neither a normalization nor a logarithm taken.
The positive scale factors may be assigned arbitrary positive values at
the first finitely many lattice spacings. -/
structure Measurements where
  spin : ℝ → ℝ
  bond : ℝ → ℝ
  coeff : ℝ → ℝ
  cov : ℝ × ℝ → ℝ
  shape : ℝ → ℝ
  x : ℝ
  cutoff : ℝ
  error : ℝ → ℝ
  spin_pos : ∀ s, 0 < spin s
  bond_pos : ∀ s, 0 < bond s
  coeff_pos : ∀ s, 0 < coeff s
  spin_ratios : Ratios spin (-2*x)
  positive : ∀ d, cutoff < d → 0 < shape d
  profile : ∀ d, cutoff < d →
    Tendsto (fun z ↦ cov z / spin z.1 ^ 2) (scales d) (𝓝 (shape d))
  small : ∀ d, cutoff < d → error d ≤ 1/2
  decay : Tendsto error atTop (𝓝 0)
  replace : ∀ d, cutoff < d → ∀ᶠ z in scales d,
    |cov z / (bond z.1 * coeff (z.1-z.2))^2 - 1| ≤ error d

namespace Measurements

variable (M : Measurements)

/-- Passage to logarithmic amplitudes. -/
def logs : Pairs where
  spin := log ∘ M.spin
  bond := log ∘ M.bond
  coeff := log ∘ M.coeff
  shape d := log (M.shape d) / 2
  cutoff := M.cutoff
  error d := M.error d + exp (-d)
  x := M.x
  ratio := (ratios_iff (Eventually.of_forall M.spin_pos)).mp M.spin_ratios
  decay := by simpa using M.decay.add tendsto_exp_neg_atTop_nhds_zero
  close d hd := by
    have hm := (M.profile d hd).log (M.positive d hd).ne'
    have ht := Metric.tendsto_nhds.mp hm (exp (-d)) (exp_pos _)
    filter_upwards [M.replace d hd, ht] with z h hz
    obtain ⟨hp,he⟩ := half_log_error h (M.small d hd)
    have hb := M.bond_pos z.1
    have hc := M.coeff_pos (z.1-z.2)
    have hs := M.spin_pos z.1
    have hq : 0 < M.cov z := (div_pos_iff_of_pos_right (pow_pos (mul_pos hb hc) 2)).mp hp
    rw [Real.dist_eq, log_div hq.ne' (pow_ne_zero _ hs.ne'), log_pow, abs_lt] at hz
    rw [log_div hq.ne' (by positivity), log_pow, log_mul hb.ne' hc.ne', abs_le] at he
    norm_num only [Nat.cast_ofNat] at hz he
    simp only [Function.comp_apply, abs_le]
    constructor <;> linarith [exp_pos (-d)]

/-- Identity for the normalized strength of the pair. -/
theorem strength {c : ℝ} (hc : Tendsto M.logs.normalized atTop (𝓝 c)) :
    Tendsto (fun s ↦ M.coeff s * M.bond s / M.spin s) atTop (𝓝 (exp c)) := by
  apply hc.rexp.congr'
  filter_upwards with s
  simp only [Pairs.normalized, logs, Function.comp_apply, exp_sub, exp_add,
    exp_log (M.coeff_pos s), exp_log (M.spin_pos s), exp_log (M.bond_pos s)]

/-- A single four-spin shape forces regular variation for both
the energy pair and the short-pair replacement coefficient. -/
theorem energy_law :
    ∃ y c : ℝ, 0 < c ∧ Ratios M.bond (-y) ∧ Ratios M.coeff (y-2*M.x) ∧
      Tendsto (fun s ↦ M.coeff s * M.bond s / M.spin s) atTop (𝓝 c) ∧
      Tendsto (fun d ↦ M.shape d * exp (2*(y-2*M.x)*d)) atTop (𝓝 (c^2)) := by
  obtain ⟨y,hy,_⟩ := M.logs.dimension
  obtain ⟨c,hc⟩ := M.logs.coefficient hy
  refine ⟨y,exp c,exp_pos c,
    (ratios_iff (Eventually.of_forall M.bond_pos)).mpr hy,
    (ratios_iff (Eventually.of_forall M.coeff_pos)).mpr
      (M.logs.coefficient_increment hy hc),M.strength hc,?_⟩
  have hf := ((M.logs.shape_limit hy hc).const_mul 2).rexp
  rw [show exp (2*c) = exp c ^ 2 by rw [two_mul, exp_add, sq]] at hf
  apply hf.congr'
  filter_upwards [eventually_gt_atTop M.cutoff] with d hd
  change exp (2 * (log (M.shape d) / 2 + (y-2*M.x)*d)) = _
  rw [mul_add, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), exp_add,
      exp_log (M.positive d hd),mul_assoc]

end Measurements

end Quench.Scales
end

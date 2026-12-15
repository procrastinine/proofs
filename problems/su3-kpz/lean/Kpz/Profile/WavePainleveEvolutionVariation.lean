module

public import Kpz.Profile.WavePainleveEvolutionBounds
public import Kpz.Profile.WavePainleveEvolutionFamily

/-!
# The integrated variation of the KP-II family

The two squares in the variation need not have finite integrals
separately. Their difference quotient is dominated by the spin
observable, the square of the auxiliary density and the derivative
of a bounded primitive.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.Painleve.Evolution

private lemma scalar_bound {Q u p g b : ℝ} (hq : 0 ≤ Q) (hu : 0 ≤ u)
    (hu' : u ≤ 1) (hp : 0 ≤ p) (hg : 0 < g) (hb : b ∈ Ioc (0:ℝ) 1)
    (he : Q*u^2 ≤ p^2/4) :
    ‖((-Q + fraction 1 b g*p - (fraction 1 b g)^2*u^2)^2 -
      (-Q)^2) / b‖ ≤ 2*Q*p + 2*p^2 + (1/(1+g))^2*u := by
  obtain ⟨hb,hb'⟩ := hb
  let c := fraction 1 b g
  let k := 1/(1+g)
  have hc : 0 ≤ c := by unfold c fraction; positivity
  have hc' : c ≤ b := by
    unfold c fraction
    exact div_le_self hb.le (le_add_of_nonneg_right (by positivity))
  have hc₂ := (pow_le_pow_left₀ hc hc' 2).trans (sq_le hb.le hb')
  have hk : c ≤ k := by
    unfold c fraction k
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hb']
  have hk₂ := pow_le_pow_left₀ hc hk 2
  have h₁ := mul_le_mul_of_nonneg_right hc₂ (sq_nonneg p)
  have h₂ : c^2*u^2 * (c^2*u^2) ≤ b*(k^2*u) := by
    apply mul_le_mul (mul_le_of_le_one_right (sq_nonneg c)
      ((sq_le hu hu').trans hu') |>.trans hc₂)
      (mul_le_mul hk₂ (sq_le hu hu') (sq_nonneg _) (sq_nonneg _)) <;> positivity
  have h₃ := mul_le_mul hc₂ he (by positivity) hb.le
  have h₄ := mul_le_mul_of_nonneg_right hc' (mul_nonneg hq hp)
  change ‖((-Q+c*p-c^2*u^2)^2-(-Q)^2)/b‖ ≤ 2*Q*p+2*p^2+k^2*u
  rw [norm_eq_abs,abs_div,abs_of_pos hb,div_le_iff₀ hb,abs_le]
  constructor
  · linarith only [sq_nonneg (c*p-c^2*u^2),h₄,
      mul_nonneg hq (mul_nonneg (sq_nonneg c) (sq_nonneg u)),mul_nonneg hb.le (sq_nonneg p),
      mul_nonneg hb.le (mul_nonneg (sq_nonneg k) hu)]
  linarith only [h₁,h₂,h₃,mul_nonneg hb.le (sq_nonneg p),
    mul_nonneg hb.le (mul_nonneg hq hp),mul_nonneg (mul_nonneg hc hp) (mul_nonneg
    (sq_nonneg c) (sq_nonneg u)),mul_nonneg hq (mul_nonneg hc hp)]

variable {T : Tilt} {H F : ℝ → ℝ} {t : ℝ}
  (hw : Weight T.q 1 H F) (ht : 0 < t) (x : ℝ)

private def majorant (T : Tilt) (t x r : ℝ) :=
  2*Q T t x r*rho T t x r + 2*rho T t x r^2 +
    (1/(1+g T t x r))^2*U T t x r

include ht in
private lemma majorant_integrable (T : Tilt) : Integrable (majorant T t x) := by
  have h := (((spin_readout T ht x).1.const_mul 2).add
    ((rho_square T ht x).const_mul 2)).add (bounded_primitive T ht x).1
  exact h.congr (.of_forall fun r => by simp only [majorant,Pi.add_apply,mul_assoc])

include hw ht

private lemma quotient_bound {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) (r : ℝ) :
    ‖(phi T F 1 b t x r^2-phi T F 1 0 t x r^2)/b‖ ≤ majorant T t x r := by
  rw [phi_value hw ht x r ((finite_parameter hb.1.le).pos ht x r T),phi_zero hw ht]
  refine scalar_bound (by unfold Q; positivity) (U_pos T x r t).le (U_le T x r t)
    (rho_nonneg T ht x r) (g_pos T ht x r) hb ?_
  rw [← pair_square T ht x r]
  exact sub_le_self _ (sq_nonneg _)

private lemma quotient_measurable {b : ℝ} (hb : 0 ≤ b) :
    AEStronglyMeasurable
      (fun r => (phi T F 1 b t x r^2-phi T F 1 0 t x r^2)/b) volume := by
  have hc {u : ℝ} (hu : 0 ≤ u) : Continuous (phi T F 1 u t x) :=
    continuous_iff_continuousAt.mpr fun z =>
      (log_third hw (finite_parameter hu) ht x z).continuousAt
  exact (((hc hb).pow 2).sub ((hc le_rfl).pow 2)).div_const b |>.aestronglyMeasurable

theorem square_difference_integrable {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) :
    Integrable (fun r => phi T F 1 b t x r^2-phi T F 1 0 t x r^2) := by
  have hi := (majorant_integrable ht x T).mono' (quotient_measurable hw ht x hb.1.le)
    (.of_forall (quotient_bound hw ht x hb))
  exact (hi.mul_const b).congr (.of_forall fun _ => div_mul_cancel₀ _ hb.1.ne')

/-- The one-sided derivative of the integral of the difference of
squares at the unperturbed potential. -/
theorem tangent_integral :
    HasDerivWithinAt
      (fun b => ∫ r, phi T F 1 b t x r^2-phi T F 1 0 t x r^2)
      (-2*(∫ r, Q T t x r * rho T t x r)) (Ioi 0) 0 := by
  have hsmall : ∀ᶠ b in 𝓝[>] (0:ℝ), b ∈ Ioc (0:ℝ) 1 :=
    by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
        with b hb hb' using ⟨hb,hb'.le⟩
  have he : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ (fun _ h => (mem_Ioi.mp h).ne')
  let Z := fun b r => (phi T F 1 b t x r^2-phi T F 1 0 t x r^2)/b
  have hlim (r : ℝ) : Tendsto (fun b => Z b r) (𝓝[>] 0)
      (𝓝 (-2 * (Q T t x r * rho T t x r))) := by
    have hh : HasDerivAt (fun b => phi T F 1 b t x r ^ 2)
        (-2 * (Q T t x r * rho T t x r)) 0 := by
      refine ((phi_tangent hw ht x r).pow 2).congr_deriv ?_
      rw [phi_zero hw ht x r]
      ring
    refine (hh.tendsto_slope.mono_left he).congr' ?_
    exact .of_forall fun b => by rw [slope_def_field,sub_zero]
  have hh := tendsto_integral_filter_of_dominated_convergence
    (F:=Z) (f:=fun r => -2 * (Q T t x r * rho T t x r)) (majorant T t x)
    (hsmall.mono fun _ hb => quotient_measurable hw ht x hb.1.le)
    (hsmall.mono fun _ hb => .of_forall (quotient_bound hw ht x hb))
    (majorant_integrable ht x T) (.of_forall hlim)
  rw [integral_const_mul] at hh
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (hh.mono_left (nhdsWithin_mono _ sdiff_subset)).congr' ?_
  exact .of_forall fun b => by simp [Z,slope_def_field,integral_div]

/-- The spin readout is minus the pairing with the initial potential,
or minus one half of the integrated first variation. -/
theorem spin_tangent :
    (∫ r, Q T t x r * rho T t x r) =
      -(∫ r, phi T F 1 0 t x r * rho T t x r) ∧
    (∫ r, Q T t x r * rho T t x r) =
      -1/2 * derivWithin (fun b => ∫ r, phi T F 1 b t x r^2-phi T F 1 0 t x r^2)
        (Ioi 0) 0 := by
  constructor
  · simp only [phi_zero hw ht,neg_mul,integral_neg,neg_neg]
  rw [(tangent_integral hw ht x).derivWithin (uniqueDiffWithinAt_Ioi _)]
  ring

end Kpz.Profile.Painleve.Evolution

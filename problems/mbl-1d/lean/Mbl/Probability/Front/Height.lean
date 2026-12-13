module

public import Mbl.Probability.Front.Selection

/-!
# Power tails for the height of a field

At trial m, the height threshold is the trial radius raised to
the power 1/p. Uniform upper and lower bounds on the tail of the
height suffice. The laws can vary with the site.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Real

namespace Mbl.Probability.Front

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} {p K d C c : ℝ}

def level (p : ℝ) (m : ℕ) := (radius m : ℝ) ^ (1 / p)

lemma radius_pos (m : ℕ) : 0 < (radius m : ℝ) := by unfold radius; positivity

lemma level_pos (p : ℝ) (m : ℕ) : 0 < level p m := rpow_pos_of_pos (radius_pos _) _

lemma level_power (hp : 0 < p) (m : ℕ) : level p m ^ p = (radius m : ℝ) := by
  rw [level, ← rpow_mul (radius_pos _).le, one_div, inv_mul_cancel₀ hp.ne', rpow_one]

lemma level_grows (hp : 0 < p) : Tendsto (level p) atTop atTop :=
  (tendsto_rpow_atTop (one_div_pos.mpr hp)).comp radius_radii.real_grows

def low (X : ℤ → Ω → ℝ) (p : ℝ) (m : ℕ) (i : ℤ) := {ω | X i ω ≤ level p m}

def high (X : ℤ → Ω → ℝ) (p : ℝ) (m : ℕ) (i : ℤ) := {ω | 8 * level p m < X i ω}

theorem height_law (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hp : 0 < p) (hC : 0 ≤ C) (hc : 0 < c)
    (ht : ∀ᶠ u : ℝ in atTop, ∀ i, c * u^(-p) ≤ μ.real {ω | u < X i ω} ∧
                                  μ.real {ω | u < X i ω} ≤ C * u^(-p)) :
    TrialLaw (fun i => MeasurableSpace.comap (X i) inferInstance) μ radius (low X p) (high X p)
      C (c * (8:ℝ)^(-p)) := by
  refine TrialLaw.of_independent (fun i => (hX i).comap_le) hi.iIndep
    (fun m i => ⟨Set.Iic (level p m),measurableSet_Iic,rfl⟩)
    (fun m i => ⟨Set.Ioi (8 * level p m),measurableSet_Ioi,rfl⟩) ?_ hC (by positivity) ?_ ?_
  · intro m i
    apply Set.disjoint_left.mpr
    intro ω h₁ h₂
    change X i ω ≤ level p m at h₁
    change 8 * level p m < X i ω at h₂
    linarith [level_pos p m]
  · filter_upwards [(level_grows hp).eventually ht] with m hm
    intro i
    have he : (low X p m i)ᶜ = {ω | level p m < X i ω} := by
      ext ω
      simp [low]
    rw [he, div_eq_mul_inv, ← level_power hp, ← rpow_neg (level_pos _ _).le]
    exact (hm i).2
  filter_upwards [((level_grows hp).const_mul_atTop (by norm_num : (0:ℝ) < 8)).eventually ht]
    with m hm
  intro i
  have hh := (hm i).1
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 8) (level_pos _ _).le,
    rpow_neg (level_pos _ _).le, level_power hp, ← mul_assoc, ← div_eq_mul_inv] at hh
  exact hh

/-- Even after all deterministic endpoint choices, double
exponential exceptional probabilities are summable. -/
lemma summable_test_cost (hp : 0 < p) (hK : 0 ≤ K) (hd : 0 < d) :
    Summable (fun m => ((↑(radius m/10 + 1 : ℕ) : ℝ)^2) * (K * exp (-exp (d*level p m)))) := by
  apply summable_exp_neg_nat.of_norm_bounded_eventually_nat
  have hx := ((tendsto_exp_mul_div_rpow_atTop p d hd).comp
    (level_grows hp)).eventually (eventually_ge_atTop 4)
  filter_upwards [hx, radius_radii.real_grows.eventually (eventually_ge_atTop K)] with m hm hk
  change 4 ≤ exp (d*level p m) / level p m ^ p at hm
  rw [level_power hp] at hm
  have h₁ := (le_div_iff₀ (radius_pos m)).mp hm
  have hr : (m : ℝ) ≤ (radius m : ℝ) := by exact_mod_cast (radius_strictMono.id_le m : m ≤ radius m)
  have hl : ((↑(radius m/10 + 1 : ℕ)) : ℝ) ≤ radius m := by
    have hu : 0 < radius m := Nat.cast_pos.mp (radius_pos _)
    exact_mod_cast (show radius m/10 + 1 ≤ radius m by omega)
  have h₂ : (radius m : ℝ) ≤ exp (radius m) := by linarith [add_one_le_exp (radius m)]
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ exp (radius m)^2 * (exp (radius m) * exp (-exp (d*level p m))) := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hl.trans h₂) _)
        (mul_le_mul_of_nonneg_right (hk.trans h₂) (by positivity)) (by positivity) (by positivity)
    _ ≤ exp (-m : ℝ) := by rw [sq, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]; linarith

end Mbl.Probability.Front

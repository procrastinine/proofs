module

public import Mbl.Limits.LocalSpectrumCalibration
public import Mbl.Limits.LocalSpectrumBand
public import Mbl.Limits.LocalSpectrumTime

/-!
# Local spectral and time windows at every scale

A probe of norm at most one is tested against a family of trial
observables with small generator norm, large overlap, and known growth
of the squared norm. The same deterministic constant controls the
frequency window and the squared norm of the time average.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Dynamics E} {x A v : E} {T f R : ℝ}

open Slow

/-- The quantities f and M may depend on the disorder. The overlap
estimate tolerates an additive error as large as the drift estimate. -/
structure Trials (D : Dynamics E) (x : E) (g η C : ℝ) (N : ℕ) (f M : ℝ) : Prop where
  probe : ‖x‖ ≤ 1
  floor_pos : 0 < f
  floor_le : f ≤ 1
  cost_pos : 0 < M
  witness : ∀ n : ℕ, N ≤ n → ∃ A v : E,
    HasDerivAt (fun t => D.U t A) v 0 ∧
    ‖A‖^2 ≤ M * size g η n ∧ ‖v‖ ≤ error g C n ∧
    f ≤ ‖⟪A,x⟫_ℂ‖ + error g C n

variable {g η C M c : ℝ} {N : ℕ}

theorem Trials.at_time (h : D.Trials x g η C N f M)
    (hk : Calibration g η C N c) (hT : 1 ≤ T) :
    ∃ (A v : E) (R : ℝ), HasDerivAt (fun t => D.U t A) v 0 ∧
      0 < R ∧ ‖A‖^2 ≤ R ∧ f/2 ≤ ‖⟪A,x⟫_ℂ‖ ∧ ‖v‖ * T * ‖x‖ ≤ f/8 ∧
      (c * f^(3+η) / M) / loss η T ≤ (f/2)^2 / (4*R) := by
  obtain ⟨n,R,hn,hR,ha,he,hl⟩ := hk.choose hT h.floor_pos h.floor_le h.cost_pos
  obtain ⟨A,v,hv,hA,hd,ho⟩ := h.witness n hn
  have h₀ := (norm_nonneg _).trans hd
  have ht := zero_le_one.trans hT
  refine ⟨A,v,R,hv,hR,hA.trans ha,?_,?_,hl⟩
  · have hh := (le_mul_of_one_le_right h₀ hT).trans he
    linarith [h.floor_pos]
  · exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) ht)
      h.probe).trans ((mul_le_mul_of_nonneg_right hd ht).trans he)

variable [CompleteSpace E]

/-- The time bound needs no assumption about a scalar spectral law. -/
theorem Trials.time (h : D.Trials x g η C N f M) (hk : Calibration g η C N c)
    (hT : 1 ≤ T) :
    (c * f^(3+η) / M) / loss η T ≤ ‖D.mean 0 T x‖^2 := by
  obtain ⟨A,v,R,hv,hR,ha,ho,he,hl⟩ := h.at_time hk hT
  exact hl.trans (slow_mean hv (zero_lt_one.trans_le hT)
    (half_pos h.floor_pos) hR ha ho (by linarith [h.floor_pos]))

/-- The scalar law is that of the normalized probe, so its frequency
weight is multiplied by the squared norm of the original vector. -/
theorem Trials.band (h : D.Trials x g η C N f M) (hk : Calibration g η C N c)
    {ν : ProbabilityMeasure ℝ}
    (hν : D.HasLaw (((‖x‖⁻¹ : ℝ) : ℂ) • x) ν) (hT : 1 ≤ T) :
    (c * f^(3+η) / M) / loss η T ≤
      ‖x‖^2 * (ν : Measure ℝ).real (Set.Icc (-T⁻¹) T⁻¹) := by
  obtain ⟨A,v,R,hv,hR,ha,ho,he,hl⟩ := h.at_time hk hT
  have hx : 0 < ‖x‖ := by
    by_contra! hh
    have hz := norm_le_zero_iff.mp hh
    rw [hz, inner_zero_right, norm_zero] at ho
    linarith [h.floor_pos]
  have hh : f/2 / ‖x‖ ≤ ‖⟪A, ((‖x‖⁻¹ : ℝ) : ℂ) • x⟫_ℂ‖ := by
    rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hx), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ho hx.le
  have hd : ‖v‖ / T⁻¹ ≤ f/2 / ‖x‖ / 4 := by
    rw [div_inv_eq_mul, div_right_comm (f/2) ‖x‖ 4, le_div_iff₀ hx]
    linarith
  have hb := hν.slow_band hv (inv_pos.mpr (zero_lt_one.trans_le hT))
    (div_pos (half_pos h.floor_pos) hx) hR ha hh hd
  refine hl.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hb (sq_nonneg _)))
  exact le_of_eq (by field_simp)

omit [CompleteSpace E] in
theorem Trials.coefficient (h : D.Trials x g η C N f M) (hk : Calibration g η C N c) :
    0 < c * f^(3+η) / M :=
  div_pos (mul_pos hk.pos (Real.rpow_pos_of_pos h.floor_pos _)) h.cost_pos

/-- All positive observation times beyond one obey these lower bounds
with the same prefactor, including in infinite-dimensional spaces. -/
theorem Trials.windows (h : D.Trials x g η C N f M) (hk : Calibration g η C N c)
    {ν : ProbabilityMeasure ℝ} (hν : D.HasLaw (((‖x‖⁻¹ : ℝ) : ℂ) • x) ν) :
    0 < c * f^(3+η) / M ∧ ∀ T : ℝ, 1 ≤ T →
      (c * f^(3+η) / M) / loss η T ≤ ‖D.mean 0 T x‖^2 ∧
      (c * f^(3+η) / M) / loss η T ≤
        ‖x‖^2 * (ν : Measure ℝ).real (Set.Icc (-T⁻¹) T⁻¹) :=
  ⟨h.coefficient hk, fun _ hT => ⟨h.time hk hT,h.band hk hν hT⟩⟩

end Dynamics

end Mbl.Limits

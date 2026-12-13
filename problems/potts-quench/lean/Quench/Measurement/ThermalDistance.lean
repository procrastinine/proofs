module

public import Quench.Measurement.BoundedReadout

/-!
# Uniform discrimination from susceptibility and bounded measurements

The constants below use only the mean response, the size of a common
domain for the cumulant estimates and the entropy bound. They do not
depend on either the number of degrees of freedom or the measurement
basis. The bounds apply to noncommuting states.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Discrimination


open Protocol

variable {J K H : Type*} [Fintype J] [Fintype K] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {ρ σ : State J H} {e : OrthonormalBasis K ℂ H} {v : K → ℝ}
  {a b c C R D A : ℝ}

def step (c C R : ℝ) := min R (c / (4*C))
def rate (c C R : ℝ) := step c C R * c / 4
def crossover (c C R : ℝ) := Real.sqrt (3 / rate c C R)
def angle (c C R : ℝ) := min (step c C R) (min 1 (1/(4*C*crossover c C R)))
def fraction (c C R : ℝ) :=
  min (1/2) (Real.exp (-C) * (angle c C R * c/2) / 4)

theorem step_pos (hc : 0 < c) (hC : 0 < C) (hR : 0 < R) :
    0 < step c C R := by unfold step; positivity

theorem rate_pos (hc : 0 < c) (hC : 0 < C) (hR : 0 < R) :
    0 < rate c C R := div_pos (mul_pos (step_pos hc hC hR) hc) (by norm_num)

theorem crossover_pos (hc : 0 < c) (hC : 0 < C) (hR : 0 < R) :
    0 < crossover c C R :=
  Real.sqrt_pos.mpr (div_pos (by norm_num) (rate_pos hc hC hR))

theorem angle_pos (hc : 0 < c) (hC : 0 < C) (hR : 0 < R) :
    0 < angle c C R := by
  have h := crossover_pos hc hC hR
  have hh := step_pos hc hC hR
  unfold angle
  positivity

theorem fraction_pos (hc : 0 < c) (hC : 0 < C) (hR : 0 < R) :
    0 < fraction c C R := by
  have h := angle_pos hc hC hR
  unfold fraction
  positivity

private theorem step_le (c R : ℝ) (hC : 0 < C) : 4*C*step c C R ≤ c := by
  rw [mul_comm, ← le_div_iff₀ (by positivity)]
  exact min_le_right _ _

theorem Readout.failure (h : Readout ρ σ e v a b c C R D)
    (hc : 0 < c) (hC : 0 < C) (hR : 0 < R) (hD : 0 ≤ D) :
    1 - distance ρ σ ≤ 2 * Real.exp (-rate c C R * D^2) :=
  h.exponential hD (step_pos hc hC hR).le (min_le_left _ _) (step_le _ _ hC)

theorem Readout.detection (h : Readout ρ σ e v a b c C R D)
    (hc : 0 < c) (hC : 0 < C) (hR : 0 < R) (hD : 0 ≤ D) :
    fraction c C R * min 1 D ≤ distance ρ σ := by
  have hf := fraction_pos hc hC hR
  rcases le_total (crossover c C R) D with hbig|hsmall
  · have hr := rate_pos hc hC hR
    have ht : 3 ≤ rate c C R * D^2 := by
      rw [mul_comm, ← div_le_iff₀ hr]
      exact (Real.sqrt_le_iff.mp hbig).2
    have hh := h.failure hc hC hR hD
    rw [neg_mul, Real.exp_neg] at hh
    have hil : (Real.exp (rate c C R * D^2))⁻¹ ≤ (4:ℝ)⁻¹ := by
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by linarith [Real.add_one_le_exp (rate c C R * D^2)])
    refine (mul_le_of_le_one_right hf.le (min_le_left 1 D)).trans ?_
    exact (min_le_left _ _).trans (by linarith)
  · have ha := angle_pos hc hC hR
    have ha' : angle c C R ≤ step c C R := min_le_left _ _
    have hb : angle c C R ≤ min 1 (1/(4*C*crossover c C R)) := min_le_right _ _
    have ht : 2*C*angle c C R ≤ c := by
      have he := mul_le_mul_of_nonneg_left ha' (show 0 ≤ 4*C by positivity)
      nlinarith only [he, step_le c R hC, mul_pos hC ha]
    have hu : 4*angle c C R*C*D ≤ 1 := by
      have hp := crossover_pos hc hC hR
      have he := (le_div_iff₀ (show 0 < 4*C*crossover c C R by positivity)).mp
        (hb.trans (min_le_right _ _))
      exact (mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 4*angle c C R*C by positivity)).trans
        (le_trans (le_of_eq (by ring)) he)
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hf.le).trans
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hD).trans
        (h.linear hD hc hC.le ha.le (ha'.trans (min_le_left _ _))
          (hb.trans (min_le_left _ _)) ht hu))

/-- Uniform lower and upper bounds at both ends of the range of trace
distance. No comparison between the eigenbases of the two states is used. -/
theorem operational_scale (h : Readout ρ σ e v a b c C R D)
    (hc : 0 < c) (hC : 0 < C) (hR : 0 < R) (hD : 0 ≤ D)
    (hρ : ρ.Faithful) (hσ : σ.Faithful) (hA : 0 ≤ A)
    (hent : ρ.relative σ + σ.relative ρ ≤ A*D^2) :
    fraction c C R * min 1 D ≤ distance ρ σ ∧
    distance ρ σ ≤ min 1 (Real.sqrt (2*A) * D) ∧
    1/16 * Real.exp (-(33+32*A*D^2)) ≤ 1 - distance ρ σ ∧
    1 - distance ρ σ ≤ 2 * Real.exp (-rate c C R * D^2) := by
  refine ⟨h.detection hc hC hR hD, le_min (distance_le_one _ _) ?_, ?_, h.failure hc hC hR hD⟩
  · refine (entropy_upper hρ hσ).trans ?_
    rw [← Real.sqrt_sq hD, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hent (by norm_num)
  · refine le_trans ?_ (entropy_error hρ hσ)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    linarith [(hρ.supported σ).relative_nonneg]

end Quench.Discrimination
end

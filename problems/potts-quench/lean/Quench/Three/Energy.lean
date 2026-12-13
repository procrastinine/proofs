module

public import Quench.Three.Fusion.Casimir
public import Quench.Potts.Rectangles.BulkPartition
public import Quench.Potts.RingAsymptotic

/-!
# The leading finite-size term of the three-state Hamiltonian for all circumferences
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three

open Real Matrix Spectral

variable {n : ℕ}

def normalization : Bulk ell := Factor.normalization ell_pos.le ell_upper

theorem calibrated : Calibrated Colour normalization :=
  calibration ell_three ell_pos.le ell_upper

theorem speed : velocity ell = 3*√3/2 := by
  rw [velocity,clock,ite_eq_right ell_pos.ne',ell,cos_pi_div_six,sin_pi_div_six]
  have := pi_pos
  field_simp
  ring

theorem rate_defect (n : ℕ) :
    -(n:ℝ) * (ringVacuum Colour n).line.rate normalization * velocity ell =
      n * (ringEnergy Colour).defect n := by
  rw [calibrated.rate_eq,(ringVacuum Colour n).line_energy,RingCost.defect,
    ← (ringVacuum Colour n).energy_as_cost,bulkEnergy,mul_assoc,
    div_mul_cancel₀ _ (velocity_pos ell_pos.le ell_upper).ne']
  ring

/-- The limit is for the actual minimum eigenvalue. Its normalization is
fixed by the two terms of the microscopic Hamiltonian. -/
theorem ground_energy :
    Tendsto (fun n : ℕ => n * (n * bulkEnergy Colour - (ringVacuum Colour n).energy))
      atTop (𝓝 (π*√3/5)) := by
  change Tendsto (fun n : ℕ => (n:ℝ) * (ringEnergy Colour).defect n) _ _
  have h := (Spectral.casimir (N := id) (ringVacuum Colour) tendsto_id).mul_const (velocity ell)
  rw [show 2*π/15*velocity ell = π*√3/5 by rw [speed];ring] at h
  exact h.congr (fun n => rate_defect n)

theorem vacuum_limit :
    Tendsto (fun n : ℕ => -(n:ℝ) * (ringVacuum Colour n).line.rate normalization)
      atTop (𝓝 (2*π/15)) := by
  have hv := (velocity_pos ell_pos.le ell_upper).ne'
  have h := ground_energy.div_const (velocity ell)
  rw [show π*√3/5/velocity ell = 2*π/15 by rw [div_eq_iff hv,speed];ring] at h
  exact h.congr (fun n => (div_eq_iff hv).mpr (rate_defect n).symm)

end Quench.Potts.Three
end

module

public import Quench.Potts.RowOperator
public import Quench.Potts.VacuumDefect
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Finite Potts rings with the angle fixed by the alphabet
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix
open scoped Matrix.Norms.L2Operator

variable (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] {n k : ℕ}

def criticalAngle := arccos (√(q C)/2)

omit [DecidableEq C] [Nonempty C] in
theorem critical_nonneg : 0 ≤ criticalAngle C := arccos_nonneg _

omit [DecidableEq C] in
theorem critical_acute : criticalAngle C < π/2 :=
  arccos_lt_pi_div_two.mpr (by have h : 0 < q C := zero_lt_one.trans_le (Inversion.one_le_q (C := C)); positivity)

omit [DecidableEq C] in
theorem critical_count (hc : q C ≤ 4) : q C = (2*cos (criticalAngle C))^2 := by
  have hp : 0 ≤ q C := zero_le_one.trans (Inversion.one_le_q (C := C))
  have hu : √(q C) ≤ 2 := by nlinarith [sq_sqrt hp]
  rw [criticalAngle,cos_arccos (by linarith [sqrt_nonneg (q C)]) (by linarith),
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sq_sqrt hp]

def criticalBulk := Factor.normalization (critical_nonneg C) (critical_acute C)

theorem critical_calibration (hc : q C ≤ 4) : Calibrated C (criticalBulk C) :=
  calibration (critical_count C hc) (critical_nonneg C) (critical_acute C)

/-- The Hamiltonian and paired-row semigroups, with only the colour
count and the lengths as inputs. -/
theorem ring_operator (hc : q C ≤ 4) (hn : 0 < n) (hk : 1 ≤ k) :
    ‖pairMatrix (ringVacuum C n) (criticalAngle C) (1/2)^k -
      (heat (finRotate n) (ringVacuum C n).energy
        (k / velocity (criticalAngle C)) (C := C)).map Complex.ofReal‖ ≤
      Cubic.powerConstant * (27/(k:ℝ)^2 + k*(1/(n:ℝ))^3) :=
  (critical_calibration C hc).operator_bound _ hn hk

theorem ring_energy (hc : q C ≤ 4) (hn : 0 < n) :
    0 ≤ n * bulkEnergy C - (ringVacuum C n).energy ∧
      n * (n * bulkEnergy C - (ringVacuum C n).energy) ≤
        (q C-1)/2 * velocity (criticalAngle C) :=
  (ringVacuum C n).casimir hn (critical_count C hc) (critical_nonneg C) (critical_acute C)

theorem ring_speed (hc : q C ≤ 4) (hn : 0 < n) (L : RowLine C (finRotate n)) :
    velocity (criticalAngle C) * (‖1 - Complex.exp (L.momentum * Complex.I)‖ -
      (q C - 1) / 2 / n) ≤ L.energy - (ringVacuum C n).energy :=
  L.speed_momentum _ hn (critical_count C hc) (critical_nonneg C) (critical_acute C)

end Quench.Potts
end

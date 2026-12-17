import Kpz.ThermalState.Conditional
import Kpz.ThermalState.Midpoint

/-!
# Gibbs transfer across a cut

The half weight of the full interval factors into the half weights
of the two subintervals and a correction operator at their boundary.
The two copies in the midpoint pairing put the correction and its
adjoint on opposite sides of the first observable. This lets us
integrate out the entire prefix by a positive map.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

/-- The data for cutting the chain before site `p`. The energy `H`
is on the full chain, `L` and `R` are on its two sides, and `E`
restores the removed interaction in the half weight. -/
structure ThermalCut (p : ℕ) (H L R : Obs d n) (β : ℝ) (E : Obs d n) : Prop where
  full : Hᴴ = H
  left : Lᴴ = L
  right : Rᴴ = R
  before : Before p L
  after : After p R
  factor : weight H (β/2) = E * weight L (β/2) * weight R (β/2)

/-- Ratio of partition functions, where each matrix contains an
identity on every unused site. -/
def cutRatio (H L R : Obs d n) (β : ℝ) :=
  (partition H β).re / (normalizer L β * (partition R β).re)

/-- Transfer through a correction operator `E`. The same formula
is used with local approximations of that operator. -/
def transfer (p : ℕ) (H L R : Obs d n) (β : ℝ) (E A : Obs d n) :=
  (cutRatio H L R β)⁻¹ • prefixState p L β (Eᴴ * A * E)

namespace ThermalCut

variable {p : ℕ} {H L R E B : Obs d n} {β : ℝ} (U : ThermalCut p H L R β E)

omit [NeZero d] in
private theorem cycle (F G E A B : Obs d n) (hc : Commute F (G * B * G)) :
    trace (G * (F * Eᴴ) * A * (E * F * G) * B) =
      trace (F * F * (Eᴴ * A * E) * (G * B * G)) := by
  let X := Eᴴ * A * E
  calc
    _ = trace (G * (F * X * F * (G * B))) := by simp only [X, Matrix.mul_assoc]
    _ = trace (F * X * (F * (G * B * G))) := by
      rw [trace_mul_comm]
      simp only [Matrix.mul_assoc]
    _ = trace (F * X * (G * B * G) * F) := by rw [hc.eq, Matrix.mul_assoc (F * X)]
    _ = _ := by
      rw [trace_mul_cycle (F * X) (G * B * G) F]
      simp only [X, Matrix.mul_assoc]

include U

theorem ratio_pos : 0 < cutRatio H L R β :=
  div_pos (partition_pos H β U.full)
    (mul_pos (normalizer_pos U.left β) (partition_pos R β U.right))

theorem ratio_eval :
    (cutRatio H L R β:ℂ) * ((normalizer L β:ℂ) * partition R β) = partition H β := by
  have eq (A : Obs d n) (h : Aᴴ = A) : ((partition A β).re:ℂ) = partition A β := by
    apply Complex.ext <;> simp [partition_im A β h]
  rw [cutRatio, Complex.ofReal_div, Complex.ofReal_mul, eq _ U.full, eq _ U.right]
  exact div_mul_cancel₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr (normalizer_pos U.left β).ne')
    (partition_ne_zero _ _ U.right))

theorem trace_factor (A : Obs d n) (hb : After p B) :
    midpointTrace H β A B =
      trace (weight L β * (Eᴴ * A * E) * (weight R (β/2) * B * weight R (β/2))) := by
  have h' : weight H (β/2) = weight R (β/2) * (weight L (β/2) * Eᴴ) := by
    have ht := congrArg Matrix.conjTranspose U.factor
    rwa [weight_conjTranspose H _ U.full, conjTranspose_mul, conjTranspose_mul,
      weight_conjTranspose L _ U.left, weight_conjTranspose R _ U.right] at ht
  have hr := U.after.boltzmann (β/2)
  have hc := commute_separate (U.before.boltzmann (β/2)) ((hr.mul hb).mul hr)
  unfold midpointTrace
  conv_lhs => arg 1; lhs; lhs; lhs; rw [h']
  rw [U.factor, cycle _ _ _ _ _ hc, ← weight_add, add_halves]

theorem trace_transfer (A : Obs d n) (hb : After p B) :
    (cutRatio H L R β:ℂ) * ((normalizer L β:ℂ) *
      midpointTrace R β (transfer p H L R β E A) B) = midpointTrace H β A B := by
  have hr := U.after.boltzmann (β/2)
  have h' := ((hr.mul hb).mul hr)
  rw [U.trace_factor A hb, trace_pairing_right h', midpointTrace, transfer, prefixState,
    ← Complex.coe_smul, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_inv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [Matrix.mul_assoc _ (weight R (β/2)) B, trace_mul_cycle _ _ (weight R (β/2) * B),
    trace_mul_comm (weight R (β/2) * B * weight R (β/2))]
  have hc := Complex.ofReal_ne_zero.mpr U.ratio_pos.ne'
  have hn := Complex.ofReal_ne_zero.mpr (normalizer_pos U.left β).ne'
  field_simp

/-- The exact transfer step for the midpoint Gibbs pairing. -/
theorem midpoint_transfer (A : Obs d n) (hb : After p B) :
    midpoint H β A B = midpoint R β (transfer p H L R β E A) B := by
  rw [midpoint, midpoint, ← U.trace_transfer A hb, ← U.ratio_eval]
  have hc := Complex.ofReal_ne_zero.mpr U.ratio_pos.ne'
  have hn := Complex.ofReal_ne_zero.mpr (normalizer_pos U.left β).ne'
  have hr := partition_ne_zero R β U.right
  field_simp

theorem expectation_transfer (A : Obs d n) :
    gibbs R β (transfer p H L R β E A) = gibbs H β A := by
  rw [← midpoint_one, ← U.midpoint_transfer A Avoid.one, midpoint_one]

end ThermalCut
end Kpz.ThermalState

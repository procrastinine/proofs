import Kpz.ThermalState.Insertion

/-!
# Transfer of an ordinary Gibbs product

To keep both halves of the Gibbs weight adjacent, put the two
corrections on the same side of the cut. After tracing over the left
side, what remains on the right is a midpoint correlation. Both the
product and its disconnected part admit this representation.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable {p a : ℕ} {H L R E A B : Obs d n} {β M : ℝ}

/-- The right observable representing an insertion on the left. -/
def ordinary (p : ℕ) (H L R : Obs d n) (β : ℝ) (E A : Obs d n) :=
  (cutRatio H L R β)⁻¹ • insertion p L β A (Eᴴ * E)

namespace ThermalCut

omit [NeZero d] in
private theorem cycle_ordinary (F G E A B : Obs d n)
    (hF : Fᴴ = F) (hg : Commute G (A * Aᴴ)) (ha : Commute Aᴴ (G * B * G)) :
    trace (G * (F * Eᴴ) * (E * F * G) * (A * Aᴴ * B)) =
      trace ((F * A)ᴴ * (Eᴴ * E) * (F * A) * (G * B * G)) := by
  calc
    _ = trace (G * (F * (Eᴴ * E) * F * (G * (A * Aᴴ)) * B)) := by
      simp only [Matrix.mul_assoc]
    _ = trace (F * (Eᴴ * E) * F * A * (Aᴴ * (G * B * G))) := by
      rw [hg.eq, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    _ = trace (F * (Eᴴ * E) * F * A * (G * B * G) * Aᴴ) := by rw [ha.eq, Matrix.mul_assoc _ (G * B * G) Aᴴ]
    _ = _ := by
      rw [trace_mul_cycle _ _ Aᴴ, conjTranspose_mul, hF]
      simp only [Matrix.mul_assoc]

variable (U : ThermalCut p H L R β E)
include U

theorem trace_ordinary (ha : Before p A) (hb : After p B) :
    trace (weight H β * (A * Aᴴ * B)) =
      trace ((weight L (β/2) * A)ᴴ * (Eᴴ * E) * (weight L (β/2) * A) *
        (weight R (β/2) * B * weight R (β/2))) := by
  have hg := U.after.boltzmann (β/2)
  rw [← weight_factor H β U.full, U.factor, conjTranspose_mul, conjTranspose_mul,
    weight_conjTranspose _ _ U.left, weight_conjTranspose _ _ U.right]
  exact cycle_ordinary _ _ _ _ _ (weight_conjTranspose _ _ U.left)
    (commute_separate (ha.mul ha.adjoint) hg).symm
    (commute_separate ha.adjoint ((hg.mul hb).mul hg))

theorem trace_ordinary_transfer (ha : Before p A) (hb : After p B) :
    (cutRatio H L R β:ℂ) * ((normalizer L β:ℂ) *
      midpointTrace R β (ordinary p H L R β E A) B) = trace (weight H β * (A * Aᴴ * B)) := by
  have hr := U.after.boltzmann (β/2)
  have h' := ((hr.mul hb).mul hr)
  rw [U.trace_ordinary ha hb, trace_pairing_right h', midpointTrace, ordinary, insertion,
    ← Complex.coe_smul, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_inv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [Matrix.mul_assoc _ (weight R (β/2)) B, trace_mul_cycle _ _ (weight R (β/2) * B),
    trace_mul_comm (weight R (β/2) * B * weight R (β/2))]
  have hc := Complex.ofReal_ne_zero.mpr U.ratio_pos.ne'
  have hn := Complex.ofReal_ne_zero.mpr (normalizer_pos U.left β).ne'
  field_simp

theorem ordinary_transfer (ha : Before p A) (hb : After p B) :
    gibbs H β (A * Aᴴ * B) = midpoint R β (ordinary p H L R β E A) B := by
  rw [gibbs, midpoint, ← U.trace_ordinary_transfer ha hb, ← U.ratio_eval]
  have hc := Complex.ofReal_ne_zero.mpr U.ratio_pos.ne'
  have hn := Complex.ofReal_ne_zero.mpr (normalizer_pos U.left β).ne'
  have hr := partition_ne_zero R β U.right
  field_simp

theorem ordinary_mean (ha : Before p A) :
    gibbs R β (ordinary p H L R β E A) = gibbs H β (A * Aᴴ) := by
  rw [← midpoint_one, ← U.ordinary_transfer ha Avoid.one, Matrix.mul_one]

theorem connected_ordinary (ha : Before p A) (hb : After p B) :
    connected H β (A * Aᴴ) B = midCov R β (ordinary p H L R β E A) B -
      gibbs H β (A * Aᴴ) * midCov R β (ordinary p H L R β E 1) B := by
  rw [connected, midCov, midCov, U.ordinary_mean ha, U.ordinary_mean Avoid.one,
    ← U.ordinary_transfer ha hb, ← U.ordinary_transfer Avoid.one hb, conjTranspose_one,
    Matrix.one_mul, Matrix.one_mul, gibbs_one H _ U.full]
  ring

end ThermalCut
end Kpz.ThermalState

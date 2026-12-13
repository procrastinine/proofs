module

public import Squeezing.SpectrumEchoOperator

@[expose] public section

/-!
# Changing the measured observable in the phase comparison
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open ChainOperators GuardHilbert Conjecture HybridGibbs
open scoped InnerProductSpace
variable {N : ℕ} {r ε β : ℝ}

namespace Magnet

variable (m : Magnet N)

open ChargeWave Radius

theorem shift_echo (T U : Op N) (β t θ : ℝ) :
    m.echo T β t θ ≤ 2*m.echo U β t θ + 8*m.intensity (T-U) β := by
  let b := m.frame
  rw [echo,echo,intensity,b.forward,b.forward,b.forward,
    Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [b.comparison_entry,b.comparison_entry,show b.entry (T-U) i j =
      b.entry T i j - b.entry U i j by rw [Frame.entry,sub_apply,inner_sub_right]; rfl]
  let p := phase (t*(b.E j-b.E i))-phase (θ*b.charge i)
  have hp : ‖p‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_phase,norm_phase]; norm_num)
  have ht : ‖p*b.entry T i j‖ ≤ ‖p*b.entry U i j‖ + 2*‖b.entry T i j-b.entry U i j‖ := by
    rw [show p*b.entry T i j = p*b.entry U i j + p*(b.entry T i j-b.entry U i j) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul p (_-_)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have ha (a c : ℝ) : (a+2*c)^2 ≤ 2*a^2+8*c^2 := by nlinarith [sq_nonneg (a-2*c)]
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (ha _ _))
    (b.prob_pos β i).le).trans_eq
  unfold p
  ring

theorem flip (T : Op N) (β : ℝ) : m.intensity (-T) β = m.intensity T β := by
  rw [intensity,intensity,m.frame.forward,m.frame.forward]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Frame.entry,neg_apply,inner_neg_right,norm_neg]
  rfl

theorem correction_cost (β : ℝ) :
    m.intensity (m.A-correct m.A) β ≤ ‖m.A‖^2*m.radial β := by
  rw [intensity,radial,m.frame.weighted,m.frame.weighted,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [expval_sq,expval_sq,mul_left_comm (‖m.A‖^2),←mul_pow]
  apply mul_le_mul_of_nonneg_left _ (m.frame.prob_pos β i).le
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [show m.A-correct m.A = -(m.A*(factor (star m.A*m.A)-1)) by
    rw [correct,mul_sub,mul_one,neg_sub],neg_apply,norm_neg]
  exact (m.A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (factor_vec _ _) (norm_nonneg _))

theorem raw_echo (β t θ : ℝ) :
    m.echo m.A β t θ ≤ 2*m.corrected.echo m.corrected.A β t θ + 8*(‖m.A‖^2*m.radial β) :=
  (m.shift_echo m.A (correct m.A) β t θ).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (m.correction_cost β) (by norm_num)))

theorem adjusted_echo (β t θ : ℝ) :
    m.corrected.echo m.corrected.A β t θ ≤ 2*m.echo m.A β t θ + 8*(‖m.A‖^2*m.radial β) := by
  apply (m.shift_echo (correct m.A) m.A β t θ).trans
  rw [←neg_sub m.A (correct m.A),m.flip]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (m.correction_cost β) (by norm_num))

end Magnet

end Squeezing.RotationSpectrum

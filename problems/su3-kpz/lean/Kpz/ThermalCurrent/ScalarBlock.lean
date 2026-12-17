import Kpz.ThermalCurrent.SpinInput
import Kpz.ThermalCurrent.BlockPhase

/-!
# Scalar renewal for the transmitted spin

Any positive probability of a singleton converts a one-vertex spin
loss into an absolute bound on the entire series. The same argument
allows an arbitrary point of the closed Fourier disk.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.ThermalState.Block

variable [NeZero d] [Nonempty α] {η : Bond d} {β : ℝ}
  {R : Gate α d} {Q : Matrix α α ℂ} {v : Fin N → ℝ}

namespace ScalarBlock

variable {L : Law} {e : ℕ → ℂ} {w D : ℝ}

theorem summable (L : Law) (he : ∀ j, ‖e j‖ ≤ 1) :
    Summable fun n => (L.physicalWeight n : ℂ) * e (n-1) := by
  refine Summable.of_norm_bounded L.physical_mass.summable fun n => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (L.physical_nonneg n)]
  exact mul_le_of_le_one_right (L.physical_nonneg _) (he _)

def transition (L : Law) (e : ℕ → ℂ) : ℂ →ₗ[ℂ] ℂ :=
  (∑' n, (L.physicalWeight n : ℂ) * e (n-1)) • LinearMap.id

/-- The singleton condition includes its probability under the length law. -/
def Gap (L : Law) (e : ℕ → ℂ) (w D : ℝ) : Prop :=
  2 ≤ D * w * (L.w 0 * (1 - ‖e 0‖^2))

def renewal (he : ∀ j, ‖e j‖ ≤ 1) (hg : Gap L e w D) :
    Renewal (transition L e) w D where
  p := L.physicalWeight
  E n x := e (n-1) * x
  A x _ := ‖x‖^2
  nonneg := L.physical_nonneg
  prob := L.physical_mass
  average x := by
    simpa only [transition, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_assoc]
      using (summable L he).hasSum.mul_right x
  stationary x := by simpa only [one_mul] using L.physical_mass.mul_right (‖x‖^2)
  schwarz x n := by
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg x) (he _)) 2
  defect x := by
    rw [norm_mul, mul_pow]
    change 2 * ‖x‖^2 ≤ D * w * (L.w 0 * (‖x‖^2 - ‖e 0‖^2 * ‖x‖^2))
    exact (mul_le_mul_of_nonneg_right (show 2 ≤ D*w*(L.w 0*(1-‖e 0‖^2)) from hg)
      (sq_nonneg ‖x‖)).trans_eq (by ring)

theorem linear (he : ∀ j, ‖e j‖ ≤ 1) (hg : Gap L e w D) (n : ℕ) :
    IsLinearMap ℂ ((renewal he hg).E n) :=
  ⟨fun _ _ => mul_add _ _ _, fun c x => by
    change e (n-1) * (c*x) = c * (e (n-1) * x)
    ring⟩

end ScalarBlock

namespace SpinInput
open ScalarBlock

variable (B : SpinInput η V v A R) (β : ℝ) (S : Scale (Z η β))
    {w D : ℝ} (hg : Gap (law η β S) (through η β R (A.act v)) w D)

theorem solves :
    (renewal (B.through_bound β) hg).Solves
      ((law η β S).source (piece η β R (A.act v))) (tailSpin η β R (A.act v)) := by
  intro k
  rw [B.tail_equation β S k]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  exact mul_assoc _ _ _

include B hg in
theorem absolute (hw : 0 < w) (hd : 0 < D) :
    Summable (fun n => ‖tailSpin η β R (A.act v) n‖) ∧
      ∑' n, ‖tailSpin η β R (A.act v) n‖ ≤ D * w * (law η β S).c⁻¹ := by
  obtain ⟨hs,hb⟩ := (law η β S).source_bound (B.piece_bound β)
  obtain ⟨hy,ht⟩ := (B.solves β S hg).absolute hw hd hs.norm
  exact ⟨hy,ht.trans (mul_le_mul_of_nonneg_left hb (mul_pos hd hw).le)⟩

end SpinInput

end Kpz.ThermalCurrent

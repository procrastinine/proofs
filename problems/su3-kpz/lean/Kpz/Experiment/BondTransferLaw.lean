import Kpz.Experiment.MeasurementVariance
import Kpz.Setting.Shift

/-!
# The measured transfer for a general bond

For a nearest-neighbour bond `η` and a Hermitian charge `q`, `bondTransferLaw η hH N t` is the
law of the charge transferred through the middle bond of the open chain `Λ_N = [1-N, N]` in the
two-measurement experiment of thm:transfer-moments: `Q_L = Σ_{1-N ≤ x ≤ 0} q_x` is measured at
times `0` and `t` under the dynamics of the interval Hamiltonian `H_{Λ_N} = Σ h_{x,x+1}`
(`Kpz.Setting.Bond.HZ`).

* `bondTransferLaw_swap`: for the swap bond it is `finiteTransferLaw`, the law of the permutation
  chain;
* `chargeLaw_phase`: the law does not change when the unitary is multiplied by a phase;
* `bondTransferLaw_eq_of_shift`: the bonds `h` and `h + c` with `c` real have the same law, since
  their interval Hamiltonians differ by a real scalar.
-/

noncomputable section

open Matrix MeasureTheory

namespace Kpz.Experiment

open Kpz.Setting Kpz.Rows.Finite Kpz.Lax

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The law of the charge transferred through the middle bond of the open chain `[1-N, N]` with
the interval Hamiltonian of the bond `η`: two projective measurements of `Q_L`, at times `0`
and `t`. -/
def bondTransferLaw (η : Bond d) (hH : qᴴ = q) (N : ℕ) (t : ℝ) : Measure ℝ :=
  chargeLaw (leftCharge_hermitian hH N)
    (NormedSpace.exp ((-t) • (Complex.I • η.HZ (1 - (N : ℤ)) (2 * N))))

/-- For the swap bond the law is that of the permutation chain. -/
theorem bondTransferLaw_swap (hH : qᴴ = q) (N : ℕ) (t : ℝ) :
    bondTransferLaw (swapBond d) hH N t = finiteTransferLaw hH N t := by
  unfold bondTransferLaw finiteTransferLaw spinUnitary
  rw [HZ_swap]

/-- The two-measurement law does not see a phase of the unitary. -/
lemma chargeLaw_phase {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (V : Matrix ι ι ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    chargeLaw hA (z • V) = chargeLaw hA V := by
  unfold chargeLaw twoLaw
  rw [map_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 2
  unfold twoWeight
  rw [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_eq_norm_sq z, hz,
    one_pow, one_mul]

/-- The bonds `h' + c` and `h'` with `c` real have the same law of the measured transfer. -/
theorem bondTransferLaw_eq_of_shift {B B' : Bond d} {c : ℝ} (hh : B.h = B'.h + (c : ℂ) • 1)
    (hH : qᴴ = q) (N : ℕ) (t : ℝ) :
    bondTransferLaw B hH N t = bondTransferLaw B' hH N t := by
  obtain ⟨z, hz⟩ := Bond.HZ_eq_of_real_shift hh (1 - (N : ℤ)) (2 * N)
  unfold bondTransferLaw
  set H' := B'.HZ (1 - (N : ℤ)) (2 * N)
  set a : ℂ := ((-t * z : ℝ) : ℂ) * Complex.I
  have hsplit : (-t) • (Complex.I • (H' + (z : ℂ) • (1 : Matrix (Cfg d (2 * N)) (Cfg d (2 * N)) ℂ)))
      = a • (1 : Matrix (Cfg d (2 * N)) (Cfg d (2 * N)) ℂ) + (-t) • (Complex.I • H') := by
    rw [smul_add, smul_add, add_comm]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, a]
    push_cast
    ring
  have hexp : NormedSpace.exp (a • (1 : Matrix (Cfg d (2 * N)) (Cfg d (2 * N)) ℂ))
      = NormedSpace.exp a • (1 : Matrix (Cfg d (2 * N)) (Cfg d (2 * N)) ℂ) := by
    rw [smul_one_eq_diagonal, Matrix.exp_diagonal, Pi.exp_def, ← smul_one_eq_diagonal]
  rw [hz, hsplit, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left a), hexp,
    smul_one_mul]
  refine chargeLaw_phase _ _ ?_
  simp only [a]
  rw [← Complex.exp_eq_exp_ℂ]
  exact Complex.norm_exp_ofReal_mul_I _

end Kpz.Experiment

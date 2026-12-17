import Kpz.ThermalState.MarginalSpin
import Kpz.ThermalState.MarkExtension

/-!
# A linear test of the right half-line

An arbitrary complex linear test on the first n sites has a limiting
output as the ordinary free Gibbs suffix grows. The limit is exactly
the positive boundary functional with no prescribed initial spins.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

/-- Replace all factors after a finite observation by identities. -/
def truncateWord (x : Word d) (n : ℕ) : Word d := fun j => if j < n then x j else 1

omit [NeZero d] in
theorem truncate_stops (x : Word d) (n : ℕ) : Stops (truncateWord x n) n :=
  fun _ h => ite_eq_right (not_lt.mpr h)

omit [NeZero d] in
theorem truncate_eq (x : Word d) (n : ℕ) :
    word (truncateWord x n) 0 n = word x 0 n := by
  simp [word, truncateWord]

theorem marginal_tensor (P : Obs d n) (Q : Obs d m) {k : ℕ} (h : k ≤ m) :
    marginal 0 (n+k) (tensor P Q) = tensor P (marginal 0 k Q) := by
  apply ext_word
  intro x
  let y := truncateWord x (n+k)
  have hy : Stops y (n+k) := truncate_stops _ _
  have ht := (hy.skip n).mono (by omega : n+k-n ≤ k)
  rw [← truncate_eq x (n+k), marginal_eval, word_pad hy (by omega),
    tensor_word, tensor_word, Nat.sub_zero, Nat.zero_sub, marginal_eval, word_pad ht (by omega)]

variable (η : Bond d) (β : ℝ) (F : ∀ n, Obs d n →ₗ[ℂ] ℂ)

/-- Scalar output in the free half-line Gibbs state. -/
def output (n : ℕ) := start η β (Segment.mixed 0) 0 (dualMatrix (F n))

theorem output_tendsto (n : ℕ) :
    Tendsto (fun r => F n (marginal 0 n (freeState η β r))) atTop (𝓝 (output η β F n)) := by
  have h := tendsto_finsetSum univ fun v _ =>
    (continuation_tendsto η β (basisWord_stops v)).const_mul (cf v (dualMatrix (F n)))
  have he (x : Word d) : startWord η β (Segment.mixed 0) 0 x = continuation η β x := by
    change ntr ((1 : Obs d 0) * word x 0 0) * continuation η β (skip x 0) = _
    rw [skip_zero, word_zero_length, Matrix.one_mul, ntr_one, one_mul]
  simp only [output, start, he]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop n] with r hr
  rw [marginal_measure, freeState_eval]
  conv_rhs => rw [← decompose_words (dualMatrix (F n))]
  simp only [map_sum, map_smul, gibbs_sum, gibbs_smul,
    fun v => word_pad (basisWord_stops v) (by omega : 0+n ≤ r)]

/-- Conditional output when the first complete block is known. -/
def initialOutput (j n : ℕ) := start η β (interval η β j) 0 (dualMatrix (F n))

theorem initialOutput_tendsto (j n : ℕ) :
    Tendsto (fun r => F n (marginal 0 n (tensor (state η β j) (freeState η β r))))
      atTop (𝓝 (initialOutput η β F j n)) := by
  refine (start_limit η β (interval η β j) (l := 0) (Nat.zero_le _) (dualMatrix (F n))).congr'
    (Eventually.of_forall fun r => ?_)
  simp only [marginal_measure]
  rfl

theorem initialOutput_prefix {j n : ℕ} (h : n ≤ j+1) :
    initialOutput η β F j n = F n (marginal 0 n (state η β j)) := by
  rw [initialOutput, start_full _ _ _ (by change 0+n ≤ j+1; omega), marginal_measure]
  rfl

theorem initialOutput_mass (S : Scale (Z η β)) (n : ℕ) :
    HasSum (fun j => ((law η β S).w j:ℂ) * initialOutput η β F j n) (output η β F n) := by
  have h := start_step η β S (Segment.mixed 0) (l := 0) le_rfl (dualMatrix (F n))
  simpa only [Segment.empty_join, initialOutput, output] using h

end Kpz.ThermalState.Block

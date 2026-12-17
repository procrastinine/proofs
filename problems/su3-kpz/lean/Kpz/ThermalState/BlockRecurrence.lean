import Kpz.ThermalState.BlockSource

/-!
# Renewal equation for the thermal response

A register crossing a complete invariant block picks up a scalar.
At its last, partially traversed block the response is determined
by the finite marginal. Applying these two rules to the limiting
free interval gives a convolution in the physical block length.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

variable (he : η.h = toCfg h) (hi : Invariant V h)
    (β : ℝ) (F : ∀ n, Obs d n →ₗ[ℂ] ℂ) (S : Scale (Z η β))
    {E : ℕ → ℂ} {Epre : ℕ → ℕ → ℂ}
    (hfull : ∀ j k (Q : Obs d k), 0 ≤ Q → ntr Q = 1 → SpinInvariant V Q →
        F (j+1+k) (tensor (state η β j) Q) = E j * F k Q)
    (hpref : ∀ j n, n ≤ j → F n (marginal 0 n (state η β j)) = Epre j n)

include he hi in
theorem output_bound (hb : ∀ n (Q : Obs d n), 0 ≤ Q → ntr Q = 1 →
    SpinInvariant V Q → ‖F n Q‖ ≤ 1) (n : ℕ) : ‖output η β F n‖ ≤ 1 := by
  refine le_of_tendsto (output_tendsto η β F n).norm ?_
  filter_upwards [eventually_ge_atTop n] with r hr
  exact hb n _ (marginal_nonnegative (freeState_nonnegative η β r) (by omega))
    (marginal_normalized (freeState_normalized η β r) (by omega))
    (free_marginal_invariant he hi β (by omega))

include he hi hfull

theorem initialOutput_full (j k : ℕ) :
    initialOutput η β F j (j+1+k) = E j * output η β F k := by
  apply tendsto_nhds_unique (initialOutput_tendsto η β F j _)
  refine ((output_tendsto η β F k).const_mul (E j)).congr' ?_
  filter_upwards [eventually_ge_atTop k] with r hr
  rw [marginal_tensor _ _ hr]
  exact (hfull j k _ (marginal_nonnegative (freeState_nonnegative η β r) (by omega))
    (marginal_normalized (freeState_normalized η β r) (by omega))
    (free_marginal_invariant he hi β (by omega))).symm

include hpref

theorem output_step (n : ℕ) :
    output η β F n = (law η β S).source Epre n +
      ∑ j ∈ range n, ((law η β S).w j:ℂ) * E j * output η β F (n-j-1) := by
  have mass := initialOutput_mass η β F S n
  have ht := mass.summable.sum_add_tsum_nat_add n
  rw [← mass.tsum_eq, ← ht, add_comm]
  refine congrArg₂ (· + ·) (tsum_congr fun j => ?_) (sum_congr rfl fun j hj => ?_)
  · rw [initialOutput_prefix _ _ _ (by omega), hpref _ _ (by omega)]
  · have hj' := mem_range.mp hj
    have heq := initialOutput_full he hi β F hfull j (n-j-1)
    rw [show j+1+(n-j-1)=n by omega] at heq
    rw [heq,mul_assoc]

theorem output_recurrence (n : ℕ) :
    output η β F n = (law η β S).source Epre n +
      ∑ j ∈ range (n+1), ((law η β S).physicalWeight (n-j):ℂ) * E (n-j-1) *
        output η β F j := by
  rw [output_step he hi β F S hfull hpref, Law.shift_convolution]

end Kpz.ThermalState.Block

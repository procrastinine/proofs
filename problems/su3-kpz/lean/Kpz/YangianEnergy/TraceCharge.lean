import Kpz.YangianEnergy.TraceInsertion
import Kpz.YangianEnergy.EdgeExpansion

/-!
# Trace sum rule for the commuting hierarchy

At zero external parameters, the susceptibility derivative is a ring
trace. Once the support fits, each translate gives twice the pair
trace, so the coefficient is exactly independent of the ring length.
-/


noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Periodic
open scoped Kronecker Matrix.Norms.Operator


open Kpz.ThermalHierarchy

namespace SpinTrace

lemma square_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Mat ι) {f : ℝ → Mat ι} (hf : Smooth f) (n : ℕ) (u : ℝ) :
    iteratedDeriv n (fun t => square T (f t)) u = square T (iteratedDeriv n f u) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, iteratedDeriv_succ]
    have h := (hf.differentiable_iteratedDeriv n
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) u).hasDerivAt
    exact ((square T).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u h
      |>.deriv

end SpinTrace

namespace RationalSquare

open SpinTrace

variable {N d L n : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ)

lemma density_trace (i : Fin L) (hn : n+2 ≤ L) :
    square (charge (V.act v)) (Q.densityAt n i) =
      2 * iteratedDeriv n (fun u => ntr ((V.act v ⊗ₖ V.act v) * Q.pairDensity u)) 0 := by
  have h (u : ℝ) : Complex.I * square (charge (V.act v)) (Q.density i n u) =
      2 * ntr ((V.act v ⊗ₖ V.act v) * Q.pairDensity u) := by
    rw [Q.trace_density v i hn, ← pair (Q.pairDensity_inv u) (V.ntr_act v), pairDensity,
      map_smul, smul_eq_mul]
  rw [densityAt, map_smul, smul_eq_mul, ← square_deriv _ (Q.smooth_density i n),
    ← iteratedDeriv_const_mul_field, funext h, iteratedDeriv_const_mul_field]

def rowMoment (n : ℕ) : ℝ :=
  (n.factorial:ℝ) * ∑ e, Q.pairWeight v e * (Gram.phase (Q.pairFrequency e) n).re

theorem charge_trace (hn : n+2 ≤ L) :
    square (charge (V.act v)) (Q.chargeAt L n) = (L:ℂ) * (2 * Q.rowMoment v n) := by
  rw [chargeAt, map_sum]
  simp_rw [Q.density_trace v _ hn, Q.pair_taylor v]
  rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, rowMoment]
  push_cast
  rfl

end RationalSquare
end Kpz.Yangian

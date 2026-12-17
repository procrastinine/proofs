import Kpz.ThermalState.MarkEstimate

/-!
# From a complete-block expectation to a physical overlap

The finite marked sum equals the usual free Gibbs pairing times the
renewal mass. Moving the insertion into the bulk therefore identifies
the stationary marked expectation with the physical limit, including
the imaginary part.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

theorem pieces_pairing (η : Bond d) (β : ℝ) (S : Scale (Z η β))
    (A : Obs d 2) (B : ∀ n, Obs d n) (i n : ℕ) :
    (law η β S).allPieces (onChain η β A B) i n =
      ((law η β S).u n:ℂ) * gibbs (η.HZ 0 n) β (padL d 0 n i 2 A * B n) := by
  rw [← freeState_eval, free_pieces η β S, Finset.sum_mul, ntr_sum, Finset.mul_sum, Law.allPieces]
  refine sum_congr rfl fun js hj => ?_
  have hu := Complex.ofReal_ne_zero.mpr ((law η β S).upos n).ne'
  rw [onChain, pairing_transport _ _ _ _ (chain_length_of_mem _ _ hj), ← Complex.coe_smul,
    Matrix.smul_mul, ntr_smul, Law.conditioned, Complex.ofReal_div,
    ← mul_assoc ((law η β S).u n:ℂ), mul_div_cancel₀ _ hu]

variable {A : Obs d 2} {B : ∀ n, Obs d n} {C : ℝ} {k : ℕ} {z : ℂ}

theorem Trims.hasSum (he : η.h = toCfg h) (hi : Invariant V h)
    (ht : Trims V A B) (β : ℝ) (S : Scale (Z η β))
    (hB : ∀ n, ‖B n‖ ≤ C * (n:ℝ)^k)
    (hz : Tendsto (fun n => gibbs (chainH η n) β
      (padL d 0 (edges n+1) (n+1) 2 A * B (edges n+1))) atTop (𝓝 z)) :
    HasSum (fun m => ((law η β S).mark m:ℂ) * markedPair η β A B m) z := by
  let L := law η β S
  have hG := ht.sees he hi β
  have hs : Summable (fun m => (L.markRaw m:ℂ) * Mark.eval (onChain η β A B) m) :=
    L.integrable (k := k) (C := ‖A‖ * C) fun m => by
      rw [markedPair_eq]; exact markedPair_norm η β A hB m
  have hu : Tendsto (fun n : ℕ => edges n+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by unfold edges; dsimp; omega) tendsto_id
  have hf : Tendsto (fun n => L.allPieces (onChain η β A B) (n+1) (n+1+n+2))
      atTop (𝓝 ((L.c:ℂ)*z)) := by
    refine ((L.complex_converges.comp hu).mul hz).congr' (Eventually.of_forall fun n => ?_)
    simp only [L, show n+1+n+2 = edges n+1 by unfold edges; omega,
      Function.comp_apply, pieces_pairing, chainH]
  have h := L.marked_sum hG hs (tendsto_add_atTop_nat 1) tendsto_id hf
  exact h.congr_fun fun m => by rw [markedPair_eq]

end Kpz.ThermalState.Block

import Kpz.Headline.Defs
import Kpz.Experiment.FiniteChainExhaustion
import Kpz.Transport.Equilibrium

/-! Proof of the main transport theorem `ThreeHalvesTransport`, which `Kpz.Headline.Defs` states
with finite matrices, their exponentials and traces alone. -/

noncomputable section
open Matrix Filter Real
open scoped Topology

namespace Kpz.Headline

variable {d : ℕ}

lemma siteOp_eq {L : ℕ} (j : Fin L) (o : Matrix (Fin d) (Fin d) ℂ) :
    siteOp j o = Kpz.Lax.loc j o := rfl

lemma swapSites_eq {L : ℕ} (i j : Fin L) :
    (swapSites i j : Matrix (Config d L) (Config d L) ℂ) = Kpz.CurrentBound.Psw i j := rfl

lemma hamiltonian_eq (L : ℕ) : hamiltonian d L = Kpz.Rows.Finite.HI d L := rfl

lemma chargeAt_eq (q : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) (x : ℤ) :
    chargeAt q N x = Kpz.Experiment.siteCharge q (-(N : ℤ)) (2 * N + 1) x := by
  unfold chargeAt Kpz.Experiment.siteCharge
  by_cases h : -(N : ℤ) ≤ x ∧ x ≤ N
  · have h' : -(N : ℤ) ≤ x ∧ x < -(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [dite_cond_eq_true (eq_true h), dite_cond_eq_true (eq_true h'), siteOp_eq]
    congr 1
    apply Fin.ext
    simp only
    omega
  · have h' : ¬ (-(N : ℤ) ≤ x ∧ x < -(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ)) := by push_cast; omega
    rw [dite_cond_eq_false (eq_false h), dite_cond_eq_false (eq_false h')]

lemma correlation_eq [NeZero d] (q : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) (t : ℝ) (x : ℤ) :
    correlation q N t x =
      trace (Kpz.Experiment.siteCharge q (-(N : ℤ)) (2 * N + 1) x *
        (Kpz.Experiment.spinUnitary d (2 * N + 1) t *
          Kpz.Experiment.siteCharge q (-(N : ℤ)) (2 * N + 1) 0 *
          Kpz.Experiment.spinUnitary d (2 * N + 1) (-t))) /
        ((d : ℂ) ^ (2 * N + 1) * (Kpz.CurrentBound.chi q : ℂ)) := by
  unfold correlation evolve
  rw [chargeAt_eq, chargeAt_eq, hamiltonian_eq]
  rfl

/-- **Three-halves transport in the SU(d) permutation chain.** The statement
`ThreeHalvesTransport` is spelled out, with Mathlib's notions alone, in `Kpz.Headline.Defs`. -/
theorem swap_chain_three_halves : ThreeHalvesTransport := by
  intro d hd q hH h0 hq
  have : NeZero d := ⟨by omega⟩
  refine ⟨Kpz.Setting.ct q, fun t x => ?_, (Kpz.Main.transport_exponents hd hH h0 hq).1,
    Kpz.Main.infinite_diffusion hd hH h0 hq⟩
  simp only [correlation_eq]
  exact Kpz.Experiment.tendsto_trace_swap_chain hH t x

end Kpz.Headline

import Kpz.Headline.Trace
import Kpz.Experiment.FiniteChainExhaustion
import Kpz.Transport.Equilibrium

/-! Proof of the main transport theorem `ThreeHalvesTransport`, which `Kpz.Headline.Defs` states
with finite matrices, their exponentials and traces alone. -/

noncomputable section
open Matrix Filter Real
open scoped Topology

namespace Kpz.Headline

variable {d : ℕ}

/-- **Three-halves transport in the SU(d) permutation chain.** The statement
`ThreeHalvesTransport` is spelled out, with Mathlib's notions alone, in `Kpz.Headline.Defs`. -/
theorem swap_chain_three_halves : ThreeHalvesTransport := by
  intro d hd q hH h0 hq
  have : NeZero d := ⟨by omega⟩
  exact ⟨Kpz.Setting.ct q, thermodynamic_ct hH, (Kpz.Main.transport_exponents hd hH h0 hq).1,
    Kpz.Main.infinite_diffusion hd hH h0 hq⟩

end Kpz.Headline

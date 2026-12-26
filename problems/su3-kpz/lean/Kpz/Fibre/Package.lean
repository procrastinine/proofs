import Kpz.Fibre.Ward
import Kpz.LaxChain.SpectralPair

/-!
# The measure-level fields of `LChain` for a general bond

The structure `GenChainData ι I S ct` of `Kpz/LaxChain/SpectralPair.lean` lists, with the statements of `Kpz.LaxChain.LChain`
(`Kpz/LaxChain/Interface.lean`), the fields `S_prob`, `I_univ` (`I_k(ℝ) = ι`), `ward`, `extend`,
`m1_cont`, `ct_summable`, `ct_sum` and `fourier`: the fields that are statements about the
measures `I_k`, `S_k` and the correlations `c_t(x)` alone.

`Bond.chainData` proves all of them for the chain with site `ℂ^d` and an arbitrary Hermitian
nearest-neighbour bond `η` conserving a Hermitian, traceless, nonzero one-site charge `q`, with
`I = η.Ik q`, `S = η.Sk q`, `ct = η.ct q` and `ι = η.iota q = τ(j²)/χ` (lem:lf-current;
lem:ward in the form of the proof of thm:lax-family). Bochner's and Lévy's theorems enter as
the proved theorems `Kpz.Inputs.bochner`, `Kpz.Inputs.levy`.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Lax
open scoped ENNReal

namespace Kpz.Setting

open Kpz.Fibre Kpz.Rows

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- **The measure-level part of the proof of thm:lax-family**: for every Hermitian bond `η` conserving a Hermitian, traceless,
nonzero charge `q`, the measures `I_k = μ^𝗑_k`, `S_k = μ^e_k` and the correlations
`c_t(x) = Re⟨q_x, U_t q_0⟩/χ` of the infinite chain satisfy every measure-level field of
`LChain`, with `ι = τ(j²)/χ`. -/
theorem Bond.chainData (η : Bond d) (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) : GenChainData (η.iota q) (η.Ik q) (η.Sk q) (η.ct q) where
  S_prob := η.Sk_prob hqH hq0 hq
  I_univ := η.Ik_univ hc hqH hq0
  ward := η.Sk_ward hc hqH hq0 hq
  extend := η.Ik_extend hc hqH hq0
  m1_cont := η.Sk_m1_cont hc hqH hq0 hq
  ct_summable := η.ct_summable hq
  ct_sum := η.ct_sum hc hqH hq0 hq
  fourier := η.Sk_fourier hqH hq0 hq

end Kpz.Setting

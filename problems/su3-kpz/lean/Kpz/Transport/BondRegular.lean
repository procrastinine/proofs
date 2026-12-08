import Kpz.Fibre.Chain
import Kpz.Transport.CurrentMoments
import Kpz.LaxChain.Regular

/-!
# Chains of nearest-neighbour bonds are regular

`Kpz.Setting.Bond.regular`: an `LChain` whose measures `I_k` are those of a bond `h` conserving a
nonzero Hermitian charge `q`, with `ι = ‖j_0‖²/χ`, is regular (`LChain.Regular`), with the moment bounds
`Bond.momentConst M_h ι` of lem:current-moments(i) and the weak continuity of `k ↦ I_k/ι`.

`swap_regular`: for every nonzero traceless Hermitian charge, the permutation chain is an `LChain`
with the constants `toL c` of Part I (`ι = 2`) whose measures and correlations are `I_k`, `S_k`,
`c_t`, and it is regular with `M_h = 1`, `ι = 2`. The results of sec:spreading and sec:clocks are proved for regular
chains and specialized to the permutation chain through `swap_regular`.
-/

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace Kpz.Setting.Bond

open Kpz.LaxChain

variable {d : ℕ} [NeZero d]

/-- **A chain of a nearest-neighbour bond is regular**: lem:current-moments(i) with the constants
`momentConst M_h ι` and the weak continuity of `k ↦ I_k/ι`. -/
theorem regular (η : Bond d) {q : Matrix (Fin d) (Fin d) ℂ} (hc : η.Conserves q) (hH : qᴴ = q)
    (hq0 : q ≠ 0) {c : LConsts} (hι : c.ι = η.iota q) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (X : LChain c H) (hI : X.I = η.Ik q) :
    X.Regular (momentConst η.M (η.iota q)) := by
  have hιp : 0 < η.iota q := hι ▸ c.ι_pos
  refine ⟨fun n k => ?_, ⟨η.IkP hc hH hq0 hιp, η.continuous_IkP hc hH hq0 hιp, fun k => ?_⟩⟩
  · rw [hI]; exact η.current_even_moment_bound hc hH hq0 n k
  · show X.I k = ENNReal.ofReal c.ι • ((ENNReal.ofReal (η.iota q))⁻¹ • η.Ik q k)
    rw [hI, hι, smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hιp).ne' ENNReal.ofReal_ne_top,
      one_smul]

end Kpz.Setting.Bond

namespace Kpz.Transport

open Kpz.Setting Kpz.LaxChain Kpz.Fibre

variable {d : ℕ} [NeZero d]

/-- **The permutation chain is a regular chain** with the constants `toL c` of Part I. -/
theorem swap_regular (hd : 2 ≤ d) :
    ∃ c : Consts, c.d = d ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
      ∃ X : LChain (toL c) (Kf d), X.Regular (Bond.momentConst 1 2) ∧
        X.I = Ik q ∧ X.S = Sk q ∧ X.ct = ct q := by
  obtain ⟨c, hc, hX⟩ := exists_concrete_chain hd
  refine ⟨c, hc, fun q hH h0 hq => ?_⟩
  obtain ⟨X, hI, hS, hct⟩ := hX q hH h0 hq
  refine ⟨X.toL, ?_, hI, hS, hct⟩
  have h := (swapBond d).regular (swap_conserves q) hH h0 (c := toL c)
    (show (2 : ℝ) = _ from (iota_swap hH h0 hq).symm) X.toL hI
  rwa [swapBond_M, iota_swap hH h0 hq] at h

end Kpz.Transport

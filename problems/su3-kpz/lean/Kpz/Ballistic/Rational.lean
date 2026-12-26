import Kpz.Ballistic.Spectral
import Kpz.ThermalOrder.RationalEnd

/-!
# The polarized test for a rational chain

The test now takes the local spin identity for the bond and the
spectral labels of an auxiliary representation. What remains of
the test is a derivative of two independent equilibrium averages.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
open Kpz.ThermalRegister
variable {N : ℕ} {𝔤 : LieAlg N} {D : Rep 𝔤 α} {V : Rep 𝔤 (Fin d)}
    {J : Type} [Fintype J] {S : PairSpectrum D V J}
    {root : J} {z : ℝ → J → ℂ} {k : Two d} {σ : ℝ} {y : Fin N → ℝ}

open Kpz.ThermalOrder (lieBracket act_admissible trace_constant)
open Kpz.ThermalOrder.Boundary (commute_of_bracket)

variable {p v : Fin N → ℝ}

theorem spectral_ballistic
    (he : η.h = toCfg k) (hi : Invariant V k) (hy : y ≠ 0)
    (ht : Test V k σ (V.act y)) (hσ : σ ≠ 0)
    (h : S.Labels root z) (hc : lieBracket 𝔤 p v = 0)
    (hd : Commute (D.act p) (D.act v)) (hv : V.act v ≠ 0)
    (hne : deriv (independent η β (D.act p) (V.act p) (D.act v) (V.act v) D.T V.T) 0 ≠ 0) :
    0 < ((polarCharge η β (act_admissible he hi p).conserved (V.act_herm p) (V.act v)
      (act_admissible he hi v).conserved (V.trace_act v) hv).spectrum.symm.I 0).real {0} := by
  obtain ⟨a⟩ := Spectral.expansion h hσ
  let G := (act_admissible he hi p).limit β
  exact expansion_ballistic a (Eventually.of_forall (Spectral.regular h he hi hy ht))
    (fun _ => (Commute.one_left _).smul_left Complex.I)
    (Detects.exchange D V (trace_constant hv))
    (inv_ne_zero (by exact_mod_cast div_ne_zero hσ two_ne_zero))
    (D.act_herm p) (D.act_herm v) hd (commute_of_bracket hc).symm
    (act_admissible he hi v) G (G.susceptibility_positive _ (V.trace_act v) hv)
    (Eventually.of_forall fun u => Spectral.total h σ u p)
    (Eventually.of_forall fun u => Spectral.total h σ u v) hne

end Kpz.Ballistic

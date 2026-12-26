import Kpz.Ballistic.Selected
import Kpz.Ballistic.MeanLimit

/-!
# Positive rank in a nonzero field

An auxiliary family with quadratic growth of its trace form and
polynomial dimension selects a nonzero central direction. Its own
integrated susceptibility is positive, so the current weight is
positive in that direction.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}

namespace Gaps

open Kpz.ThermalOrder.Boundary (vary vary_admissible commute_of_bracket)
open Kpz.ThermalDefect
variable [NeZero d] {η : Bond d} {β : ℝ} {ψ Q : One d}
variable {n : ℕ → ℕ} [∀ s, NeZero (n s)] (A : ∀ s, Rep 𝔤 (Fin (n s)))
    {w : Fin N → ℝ} {φ : ℕ → ℕ}
open Kpz.ThermalOrder.Boundary (rational_end chi integrated_positive)
open Kpz.ThermalRegister
variable {k : Two d} {σ : ℝ} {y : Fin N → ℝ}

theorem charged (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hσ : σ ≠ 0)
    (hV : V.cT ≠ 0) (hp : p ≠ 0)
    (hg : ∃ lo hi : ℝ, 0 < lo ∧ ∀ᶠ s : ℕ in atTop,
      lo*(s:ℝ)^2 ≤ (A s).cT ∧ (A s).cT ≤ hi*(s:ℝ)^2)
    (hn : ∃ k : ℕ, ∀ᶠ s in atTop, n s ≤ (s+1)^k)
    (hl : ∀ᶠ s in atTop, ∃ (J : Type) (_ : Fintype J)
      (S : PairSpectrum (A s) V J) (r : J) (z : ℝ → J → ℂ), S.Labels r z) (β : ℝ) :
    ∃ w ∈ Drude.center 𝔤 p, 0 < p ⬝ᵥ w ∧ 0 < Drude.spin (act_admissible he hi p) β V w := by
  obtain ⟨w,hw,hw',φ,hφ,hm⟩ := cluster A hp hg hn
  obtain ⟨hv,hder⟩ := own_response (singles A) he hi hy ht hσ hV hw hw'
    (by simpa only [Fintype.card_fin] using hn) (singles_concentrated A hV φ p) hφ hm β
  obtain ⟨i,⟨J,_,S,r,z,h⟩,hi'⟩ := ((hφ.tendsto_atTop.eventually hl).and hder).exists
  have hc := mem_centralizer.mp (Drude.center_le 𝔤 p hw)
  refine ⟨w,hw,hw',(Drude.spin_positive_iff _ _ (act_admissible he hi w).conserved hv).mpr ?_⟩
  exact spectral_ballistic he hi hy ht hσ h hc (commute_of_bracket hc).symm hv hi'

end Gaps
end Kpz.Ballistic

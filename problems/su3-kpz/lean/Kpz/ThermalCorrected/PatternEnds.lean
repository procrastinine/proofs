import Kpz.ThermalCorrected.PatternRows
import Kpz.ThermalCorrected.ChargeRow

/-!
# The end terms of the rows of a pattern

The rows move the energy of the bonds in a chain with a term at the first sites to the energy with a term at the last sites. If the interaction contains terms on single sites, then
these two terms do not become small for a large register, but their norms stay bounded.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian
open Kpz.Yangian.Corrected.Window SpinMoment Kpz.ThermalState.Block
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d e m n p r s L x : ℕ} [NeZero d] {S : Cartesian (One d)} {b u κ : ℝ} {η : Bond d} {γ : Type} [Fintype γ] [DecidableEq γ]

namespace Pattern
variable {P : Pattern S γ} (h : (P.tagged κ).Passes r) (hw : ∀ c, (P.tagged κ).width c ≤ r) (hR : Ready L ((P.tagged κ).size L) b p s) (hu : |u| ≤ 1/2) (f : Completion S)

/-- The term of the rows at the first sites of a chain. -/
def Passes.enter (e n : ℕ) : Joint (SymIdx 2 s) d (n+1) := startTerm (h.units hw hR (n+1)) hu (fun a => ((none : Option γ),a)) f e 0

/-- The term of the rows at the last sites before a cut. -/
def Passes.leave (e n x : ℕ) : Joint (SymIdx 2 s) d (n+1) := stopTerm (h.units hw hR (n+1)) hu (fun a => ((none : Option γ),a)) f e x

lemma Passes.enter_herm (e n : ℕ) : (h.enter hw hR hu f e n)ᴴ = h.enter hw hR hu f e n := start_herm _ hu _ f e 0

lemma Passes.leave_herm (e n x : ℕ) : (h.leave hw hR hu f e n x)ᴴ = h.leave hw hR hu f e n x := stop_herm _ hu _ f e x

lemma Passes.enter_sites (he : 0 < e) {y : Fin (n+1)} (hy : e ≤ y.val) : (SU (SymIdx 2 s) y).Comm (h.enter hw hR hu f e n) :=
  ((P.tagged κ).realSpins n).start_sites _ hu _ f (h.tested hw (n+1)) he 0 (by omega)

lemma Passes.leave_sites (he : 0 < e) (hx : 0 < x) {y : Fin (n+1)} (hy : y.val < x-e ∨ x ≤ y.val) : (SU (SymIdx 2 s) y).Comm (h.leave hw hR hu f e n x) :=
  ((P.tagged κ).realSpins n).stop_sites _ hu _ f (h.tested hw (n+1)) he hx hy

lemma Passes.enter_spin (he : e ≤ n+1) (a : Fin 3) :
    Commute (h.enter hw hR hu f e n) (auxHom _ _ (Symmetric.spin s a) + siteHom (SymIdx 2 s) _ (∑ j : Fin (n+1), loc j (S a))) :=
  ((P.tagged κ).realSpins n).start_spin _ hu _ f (h.tested hw (n+1)) he a

lemma Passes.ends_norm (hs : 4 ≤ s) (he : e ≤ L) (ha : |u| ≤ b/2) (hc : 4*Family.variationCost L ((P.tagged κ).size L)/s ≤ 1) (n x : ℕ) :
    ‖h.enter hw hR hu f e n‖+‖h.leave hw hR hu f e n x‖ ≤ f.bound :=
  (ends_size _ hu _ f (h.tested hw (n+1)) ((P.tagged κ).windows (n+1) L) hR hs he ha 0 x).trans (add_le_add hc le_rfl)

end Pattern
end Kpz.ThermalTransport.FiniteRow

import Kpz.ThermalCorrected.FieldTransfer
import Kpz.ThermalCorrected.WordCharge

/-!
# Equilibrium rows for the same physical correction

The row matrices are independent of the Hamiltonian. In a fixed
field the incoming equilibrium term is zero. This also removes
the change of the incoming term when the registers are reordered.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing




variable {d m : ℕ} [NeZero d] {S : Cartesian (One d)} {η ξ : Bond d} {κ β : ℝ}
    {γ : Type} [Fintype γ] [DecidableEq γ] {P₀ : Pattern S γ} {f g : Completion S}
    {field : Option (One d)}

inductive EquilibriumRows (P₀ : Pattern S γ) (η : Bond d) (f : Completion S) :
    Bond d → Completion S → ℝ → Option (One d) → Prop
  | thermal (β : ℝ) : EquilibriumRows P₀ η f η f β none
  | product {ψ : One d} (hp : P₀.Neutral ψ) (hc : η.Conserves ψ)
      (hf : Commute ψ f.first) :
      EquilibriumRows P₀ η f (fieldBond hp.neg.real) (fieldEnd hp.neg) 1 (some ψ)

namespace EquilibriumRows
variable (H : EquilibriumRows P₀ η f ξ g β field)
include H

theorem choice : StaticChoice η (S 2) f.size ξ β g.size field := by
  cases H with
  | thermal => exact .thermal _
  | product hp hc hf =>
    refine .product hp.real hc (hp.spin 2) ?_
    simp [Completion.size,fieldEnd]

theorem flows (hη : Isotropic η S) : FlowPair ξ η S := by
  cases H with
  | thermal => exact .same hη
  | product hp hc hf => exact .product hp.neg.real hp.neg.spin hη

variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {R : Registers Ω ι}

theorem ends (hη : Isotropic η S) (hB : P₀.Boundary η f κ m) {r : ℕ} (h : (P₀.tagged κ).Passes r) (hw : ∀ c, (P₀.tagged κ).width c ≤ r) {L e p : ℕ} {b u : ℝ}
    (hR : ∀ i, Ready L ((P₀.tagged κ).size L) b p (R.size i)) (hu : |u| ≤ 1/2) (ha : |u| ≤ b/2) (hs : ∀ i, 4 ≤ R.size i) (hp : 0 < p) (he : 0 < e) (hl : 2*p*r+1 ≤ e)
    (hm : m+1 ≤ e) (hL : 2*e+1 ≤ L) {n : ℕ} (hn : e ≤ n+1) :
    let E := patternEnds R hη hB h hw hR hu ha hs hp he hl hm hL n
    (∀ ψ, field = some ψ → E.Conserves ψ (fun _ => 0)) ∧
      ∃ F : RegisterEnds (patternRows R h hw hR hu ha hs hp he (by omega) hL) ξ n
          (fun i => (2*(n+1 : ℕ)+1)*trainPrice P₀ κ ξ g L p e/(R.size i : ℝ)^p) g.size,
        (∀ i a, Commute (F.enter i) (auxHom _ _ (Symmetric.spin (R.size i) a) +
          siteHom (SymIdx 2 (R.size i)) _ (∑ j : Fin (n+1), loc j (S a)))) ∧
        ∀ T, F.incoming T = initialTerm field (E.incoming T) := by
  intro E
  cases H with
  | thermal =>
    exact ⟨by simp,E,fun i a => h.enter_spin hw (hR i) hu f hn a,fun _ => rfl⟩
  | product hψ hc hf =>
    refine ⟨?_,fieldEnds R hψ.neg h hw hR hu ha hs hp he hl hL n,?_,?_⟩
    · rintro _ ⟨⟩
      constructor
      · intro i
        rw [map_zero,zero_add]
        exact (hψ.tagged κ).row h hw (hR i) hu (n+1) 0 (n+1) e
      · intro i
        rw [map_zero,zero_add]
        exact hψ.enter hu h hw (hR i) hf e n
    · exact fun _ _ => Commute.zero_left _
    · exact fun T => RegisterEnds.incoming_zero R _ (fun _ => rfl) T

end EquilibriumRows

omit [NeZero d] in
theorem initial_sort {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
    {X Y U : Joint σ d (n+1)} {δ : ℝ} (field : Option (One d)) (hs : ‖U*X-Y*U‖ ≤ δ) :
    ‖U*initialTerm field X - initialTerm field Y*U‖ ≤ δ := by
  cases field
  · exact hs
  · simpa [initialTerm] using (norm_nonneg _).trans hs

end Kpz.ThermalCorrected

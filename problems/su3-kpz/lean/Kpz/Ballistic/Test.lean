import Kpz.Ballistic.Attached
import Kpz.Ballistic.EvenCenter

/-!
# The ballistic test at one end

For an ordinary unitary gate it suffices that the register commutant
is scalar. Averaging the register term over cuts removes the need to
control other eigenvalues on the unit circle, or to assume mixing
for the reversed pass.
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
variable {F : ℝ → Gate α d} {u : ℝ}

def Mixes (R : Gate α d) (τ : Matrix α α ℂ := 1) : Prop :=
  ∀ (Z : Matrix α α ℂ) (ζ : ℂ), Commute Z τ → ‖ζ‖ = 1 →
    R.Rᴴ * auxHom α _ Z * R.R = ζ • auxHom α _ Z → ∃ z : ℂ, Z = z • 1

omit [Nonempty α] [NeZero d] in
lemma Mixes.evenSimple {τ : Matrix α α ℂ} (h : Mixes R τ) : EvenSimple τ R := by
  intro Z he hz
  refine h Z 1 he norm_one ?_
  rw [Matrix.mul_assoc,← hz.eq,← Matrix.mul_assoc,R.unit_left,Matrix.one_mul,one_smul]

omit [Nonempty α] [NeZero d] in
lemma Mixes.simple (h : Mixes R 1) : Simple R :=
  fun Z => h.evenSimple Z (Commute.one_right Z)

/-- The observable is the rapidity derivative of the incoming coupling.
The argument of the resulting function varies the field, keeping the
gate fixed. -/
def endTest (η : Bond d) (β : ℝ) (P : Matrix α α ℂ) (ψ : One d) (Q : Matrix α α ℂ)
    (q : One d) (F : ℝ → Gate α d) (u : ℝ) :=
  endMean η β P ψ (coupling F false u) (deriv (coupling F false) u) Q q

/-- A nonzero end response forces a positive atom at zero frequency.
The parity on the chain and on the register may be nontrivial. -/
theorem Regular.graded_ballistic (h : Regular η F u) {g : One d} {τ : Matrix α α ℂ}
    (hs : EvenSimple τ (F u)) (hg : gᴴ = g) (hgg : g * g = 1)
    (he : Commute η.h (tp g)) (ht : τᴴ = τ) (hψ : Commute ψ g) (hτ : Commute Q τ)
    (hr : ∀ᶠ t in 𝓝 u, Commute (F t).R (τ ⊗ₖ g))
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hpq : Commute P Q) (hc : Commute ψ q)
    (hq : Admissible η q) (G : GibbsLimit η β ψ) (hχ : 0 < G.susceptibility q)
    (hF : ∀ᶠ t in 𝓝 u, Commute (F t).R (localCharge P ψ))
    (hQF : ∀ᶠ t in 𝓝 u, Commute (F t).R (localCharge Q q))
    (hne : deriv (endTest η β P ψ Q q F u) 0 ≠ 0) :
    0 < ((G.charge q hq.conserved hχ).spectrum.symm.I 0).real {0} := by
  obtain ⟨J,hC,hE⟩ := h.jet
  have hp := h.symmetry hC hP ⟨G.real,G.conserved⟩ hF
  have hq' := h.symmetry hC hQ hq hQF
  have ha := J.of_even hs hg hgg he ht hψ hτ hr.self_of_nhds
    (by rw [hC]; exact coupling_commute h.diff hr false)
  refine J.ballistic hp hq' hpq hc ha G hχ ?_
  rw [hC,hE]
  exact hne

theorem Regular.ballistic (h : Regular η F u) (hs : Simple (F u))
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hpq : Commute P Q) (hc : Commute ψ q)
    (hq : Admissible η q) (G : GibbsLimit η β ψ) (hχ : 0 < G.susceptibility q)
    (hF : ∀ᶠ t in 𝓝 u, Commute (F t).R (localCharge P ψ))
    (hQF : ∀ᶠ t in 𝓝 u, Commute (F t).R (localCharge Q q))
    (hne : deriv (endTest η β P ψ Q q F u) 0 ≠ 0) :
    0 < ((G.charge q hq.conserved hχ).spectrum.symm.I 0).real {0} := by
  refine h.graded_ballistic (τ:=1) (g:=1) (fun Z _ => hs Z) (by simp) (by simp)
    (by rw [tp_one]; exact Commute.one_right _) (by simp)
    (Commute.one_right _) (Commute.one_right _) ?_ hP hQ hpq hc hq G hχ hF hQF hne
  exact Eventually.of_forall fun t => by rw [one_kronecker_one]; exact Commute.one_right _

theorem Regular.end_limit (h : Regular η F u)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hpq : Commute P Q) (hc : Commute ψ q)
    (hp : Admissible η ψ) (hq : Admissible η q)
    (hF : ∀ᶠ t in 𝓝 u, Commute (F t).R (localCharge P ψ))
    (hQF : ∀ᶠ t in 𝓝 u, Commute (F t).R (localCharge Q q))
    (β : ℝ) :
    (∀ v : ℝ, |v| ≤ 2 →
      Tendsto (fun n => measured η β P ψ (coupling F false u)
        (deriv (coupling F false) u) Q q n v) atTop (𝓝 (endTest η β P ψ Q q F u v))) ∧
    HasDerivAt (endTest η β P ψ Q q F u)
      (Boundary.response (fieldAt η β hp.herm false)
        (attachment β P ψ (coupling F false u)) (deriv (coupling F false) u) Q q) 0 := by
  obtain ⟨J,hC,hE⟩ := h.jet
  have hp' := h.symmetry hC hP hp hF
  have hq' := h.symmetry hC hQ hq hQF
  constructor
  · intro v hv
    have hl := J.end_limit hp' hq' hpq hc β hv
    rw [hC,hE] at hl
    exact hl
  · rw [endTest,endMean_eq η β P hp.herm]
    have hh := J.compatible hp' hq' hpq hc β
    rw [hC] at hh
    exact hh.hasDerivAt _

end Kpz.Ballistic

import Kpz.ThermalCurrent.GradedSite
import Kpz.ThermalCurrent.VertexGradeTable
import Kpz.ThermalCurrent.VertexRootRay
import Kpz.ThermalRegister.AdjointRay

/-!
# Finite-temperature transport from a single finite representation

A grading on the physical root system and multiplicity one at each
physical grade suffice. The adjoint constructs all required auxiliary
powers, and two root cascades control their restrictions. No scattering
data or hypotheses on an infinite sequence of representations enter
the transport statements.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.Yangian Kpz.ThermalTransport
open Filter Kpz.ThermalRegister Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {L J : Type} [Fintype L] [Fintype J] {m : ℕ}
    {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {η : Bond d} {k : Two d} {σ : ℝ} {y v : Fin N → ℝ}

namespace SiteRay

theorem automatic {S : Kpz.LaxFamily.Setting N d} {U : RootBasis S.V L J}
    (h : SiteRay U ω ρ ν) (hy : y ≠ 0)
    (ht : Test S.V S.h σ (S.V.act y)) (hσ : σ ≠ 0) :
    ∃ (D : ℕ → ℕ) (_ : ∀ s, NeZero (D s)) (A : ∀ s, Rep S.𝔤 (Fin (D s)))
      (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s)), GradedHyp X := by
  have : Nonempty J := ⟨h.long.choose⟩
  obtain ⟨_,gaps,ha⟩ := Casimir.adjoint_realizations (S:=S) h.frame h.full h.grades h.long
  exact h.graded gaps ha hy ht hσ

variable {U : RootBasis V L J} (h : SiteRay U ω ρ ν)
include h

theorem rows : GradedSite V := by
  intro hd k hh hi y σ hy hσ ht
  exact h.automatic (S:=ht.setting hd hh hi hy hσ) hy ht hσ


/-- For a site with one Levi constituent at each grade, the coefficient
of the ordered-pair equation decides all transport laws at every finite
temperature. The direction of the spin used in the equation and that
of the measured spin can be chosen independently. -/
theorem transport_iff (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hv : v ≠ 0) (β : ℝ) :
    ThreeHalves η (V.act v) β ↔ σ ≠ 0 := by
  have : Nonempty J := ⟨h.long.choose⟩
  exact h.rows.transport_iff h.frame he hi hy ht hv β

/-- On a nonscalar open chain it suffices to test a subextensive
squared commutator in one spin direction. -/
theorem transport_of_open (he : η.h = toCfg k) (hn : ∀ z : ℂ, k ≠ z • 1)
    (hy : y ≠ 0) (hs : Small (Yangian.size V η (V.act y))) (hv : v ≠ 0) (β : ℝ) :
    ThreeHalves η (V.act v) β := by
  have : Nonempty J := ⟨h.long.choose⟩
  exact h.rows.transport_of_open h.frame he hn hy hs hv β

end SiteRay

namespace RootFrame

variable {U : RootBasis V L J} (h : RootFrame U ρ)
include h

theorem grading_rows
    (hw : Casimir.FullRank U.rootWeight)
    (hg : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hl : ∃ j, ω ⬝ᵥ U.rootWeight j = 1 ∧ U.rootWeight j ⬝ᵥ U.rootWeight j = 2)
    (hs : ∀ b, Module.finrank ℂ (gradeLines U ω b) ≤ 1) : GradedSite V := by
  obtain ⟨μ,x,hx⟩ := h.highest
  obtain ⟨m,ν,ha⟩ := SiteRay.of_lines h hx hw hg hl hs
  exact ha.rows

/-- A dimension check on the grading eigenspaces suffices. No
highest vectors, auxiliary powers or scattering data are supplied. -/
theorem transport_iff
    (hw : Casimir.FullRank U.rootWeight)
    (hg : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hl : ∃ j, ω ⬝ᵥ U.rootWeight j = 1 ∧ U.rootWeight j ⬝ᵥ U.rootWeight j = 2)
    (hs : ∀ b, Module.finrank ℂ (gradeLines U ω b) ≤ 1)
    (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hv : v ≠ 0) (β : ℝ) :
    ThreeHalves η (V.act v) β ↔ σ ≠ 0 := by
  have : Nonempty J := ⟨hl.choose⟩
  exact (h.grading_rows hw hg hl hs).transport_iff h he hi hy ht hv β

theorem transport_of_open
    (hw : Casimir.FullRank U.rootWeight)
    (hg : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hl : ∃ j, ω ⬝ᵥ U.rootWeight j = 1 ∧ U.rootWeight j ⬝ᵥ U.rootWeight j = 2)
    (hs : ∀ b, Module.finrank ℂ (gradeLines U ω b) ≤ 1)
    (he : η.h = toCfg k) (hn : ∀ z : ℂ, k ≠ z • 1)
    (hy : y ≠ 0) (ho : Small (Yangian.size V η (V.act y))) (hv : v ≠ 0) (β : ℝ) :
    ThreeHalves η (V.act v) β := by
  have : Nonempty J := ⟨hl.choose⟩
  exact (h.grading_rows hw hg hl hs).transport_of_open h he hn hy ho hv β

end RootFrame
end Kpz.ThermalCurrent

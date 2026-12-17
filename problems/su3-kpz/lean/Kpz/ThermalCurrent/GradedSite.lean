import Kpz.ThermalCurrent.GradedTransport
import Kpz.ThermalCurrent.VertexHighestLine
import Kpz.ThermalCurrent.FrozenBond
import Kpz.Yangian.OpenTest
import Kpz.Experiment.TransferFourth

/-!
# From a family of graded rows to all passing interactions

Construction of the rows depends on the representation and its
grading. The passage from these rows to the transport laws, including
the vanishing coefficient and the open chain criterion, is common
to all such constructions.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.Yangian Kpz.ThermalTransport
open Filter Kpz.ThermalRegister Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {L J : Type} [Fintype L] [Fintype J]
    {ω ρ : L → ℝ}
    {η : Bond d} {k : Two d} {σ : ℝ} {y v : Fin N → ℝ}

/-- Every passing bond on the site admits graded rows. Only
the finite spin representation is fixed in this predicate. -/
def GradedSite (V : Rep G (Fin d)) : Prop :=
  ∀ (hd : 2 ≤ d) (k : Two d) (hh : kᴴ = k) (hi : Invariant V k)
    (y : Fin N → ℝ) (σ : ℝ) (hy : y ≠ 0) (hσ : σ ≠ 0) (ht : Test V k σ (V.act y)),
    let S := ht.setting hd hh hi hy hσ
    ∃ (D : ℕ → ℕ) (_ : ∀ s, NeZero (D s)) (A : ∀ s, Rep G (Fin (D s)))
      (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s)), GradedHyp X

namespace GradedSite

variable [Nonempty J] {U : RootBasis V L J} (rows : GradedSite V) (h : RootFrame U ρ)
include rows h

theorem transport_iff (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hv : v ≠ 0) (β : ℝ) :
    ThreeHalves η (V.act v) β ↔ σ ≠ 0 := by
  constructor
  · intro hc hz
    subst σ
    exact (zero_test_no_transport he hi hy ht _ _).2.2.2 hc
  intro hσ
  have hh : kᴴ = k := by
    apply (Matrix.reindexAlgEquiv ℂ ℂ (cfgEquiv d)).injective
    change toCfg kᴴ = toCfg k
    rw [← toCfg_conjTranspose,← he,η.herm]
  have hn := V.act_ne_zero h.positive v hv
  have hd := Kpz.Experiment.two_le_of_traceless hn (V.trace_act v)
  obtain ⟨μ,x,hx⟩ := h.highest
  obtain ⟨D,inst,A,X,hf⟩ := rows hd k hh hi y σ hy hσ ht
  exact graded_of_test he hx h.faithful h.chamber hf hy ht hσ hn β

/-- On a nonscalar open chain it suffices to test a subextensive
squared commutator in one spin direction. -/
theorem transport_of_open (he : η.h = toCfg k) (hn : ∀ z : ℂ, k ≠ z • 1)
    (hy : y ≠ 0) (hs : Small (Yangian.size V η (V.act y))) (hv : v ≠ 0) (β : ℝ) :
    ThreeHalves η (V.act v) β := by
  obtain ⟨σ,hσ,ht⟩ := (open_criterion he h.positive hn hy).mp hs
  exact (rows.transport_iff h he (hs.invariant he h.positive hy) hy (ht y) hv β).mpr hσ

end GradedSite
end Kpz.ThermalCurrent

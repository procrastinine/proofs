import Kpz.ThermalCurrent.LaxCut
import Kpz.ThermalTransport.Unitary

/-!
# Invertibility on the thermal Hilbert space

The reverse sweep controls the distance from a local vector to the
range of the forward row. For two-eigenvalue Lax families both sweeps
are absorbed at the trace, including at nonzero rapidities.
-/

noncomputable section

open Matrix Kpz.ThermalTransport Kpz.ThermalState Kpz.Yangian Kpz.Lax Kpz.LaxFamily
  Kpz.Setting Kpz.CurrentBound Kpz.Rows Kpz.Profile

namespace Kpz.ThermalCurrent

variable {N d s : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {q : One d} {G : GibbsLimit η β}

theorem Realizes.unitary {R : Gate α d} {Q : Matrix α α ℂ} {C : G.PhysicalCut q}
    (h : Realizes R Q C) (T : Train η R) {M c L : ℝ} (ha : R.Absorbs M c L)
    (hb : (inverseGate R).Absorbs M c L) (hc : 0 < c) (hL : 0 < L) :
    C.T ∈ unitary (G.form.H →L[ℂ] G.form.H) :=
  C.unitary_of_absorbs T h.action ha hb hc hL

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
  [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {F : LaxData S ι}

theorem lax_unitary [Nonempty (ι s)] (he : η.h = toCfg S.h)
    {h1 : F.R1} (h2 : F.R2) (h5 : F.R5) {hs : 1 ≤ s} {u : ℝ}
    {Q : Matrix (ι s) (ι s) ℂ} {C : G.PhysicalCut q}
    (h : Realizes (laxGate F h1 s hs u) Q C) :
    C.T ∈ unitary (G.form.H →L[ℂ] G.form.H) := by
  obtain ⟨L,hL,ha,hb⟩ := lax_absorption h1 h5 hs u
  obtain ⟨M,w,hm,hg⟩ := (suthGate_lax F h1 h2 hs u).sutherland
  have ht : SuthGate (laxGate F h1 s hs u) η :=
    ⟨⟨M,w,he.trans hm,hg⟩,(suthGate_lax F h1 h2 hs u).real_part,
      (suthGate_lax F h1 h2 hs u).site_trace⟩
  obtain ⟨T⟩ := Train.of_gate ht
  exact h.unitary T ha hb (half_pos (Real.log_pos (by norm_num : (1:ℝ)<2))) hL

end Kpz.ThermalCurrent

import Kpz.ThermalPressure.WeightShift
import Kpz.ThermalDefect.RectangleSite

/-!
# From the pair spectra to the scalar source and thermal fusion

The self-pair only needs its phases and the value at zero. For the
auxiliary-physical pair the uniform depth estimate will also control
the expansion as the auxiliary power grows.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open Kpz.Yangian.Thermodynamic
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet

variable {d N k m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {site i : RowIndex k}
    {α : Type} [Fintype α] [DecidableEq α] {A : Rep G α}
    {J I L : Type} [Fintype J] [Fintype I] [Fintype L]
    {D : ℕ} {b : ℂ}


namespace Kpz.ThermalPressure

def SwapChart (A : Rep G α) : Prop :=
  ∃ (J I : Type) (_ : Fintype J) (_ : Fintype I)
    (S : PairSpectrum A A J) (C : Coordinates J I),
    C.Matches S ∧ Phases C ∧ spectralGate S C 0 = swapM

omit [NeZero d] in
theorem SwapChart.of_square {s : ℕ} {T : TensorSquare V J}
    (C : Cominuscule T.pair s s I L)
    (hh : C.IntegralHeights) {j : J} (hj : T.ε j = 1) (hz : ∀ a, C.m j a = 0) :
    SwapChart V :=
  ⟨J,I,_,_,_,_,C.matches_spectrum,hh.phases,Cominuscule.square_swap hj hz⟩

omit [NeZero d] in
theorem Chart.of_weights {p : ℕ} (R : SpectralRow Q) {A : Rep G R.Aux}
    {P : PairSpectrum A V J} (C : Cominuscule P (i.2+1) p I L)
    (h : C.IntegralHeights) (hl : Fintype.card I * p ≤ D)
    (hu : ∀ a, (p:ℝ) + C.ρ ⬝ᵥ C.roots.γ a ≤ D)
    (he : R.U = spectralGate P C.chart) : Chart R A i D :=
  ⟨J,I,_,_,_,_,C.matches_spectrum,h.phases,C.depth hl hu,he⟩

omit [NeZero d] in
lemma Chart.atoms {R : SpectralRow Q} {A : Rep G R.Aux}
    (h : Chart R A i D) (g : SwapChart A) :
    ∃ x, Slots.SpectralData R x := by
  obtain ⟨J,I,_,_,P,C,hp,hf,-,he⟩ := h
  obtain ⟨J',I',_,_,S,C',hs,hf',ht⟩ := g
  exact ⟨_,.channel hp hf hs hf' ht he rfl⟩

end Kpz.ThermalPressure

namespace Kpz.ThermalDefect.Slots.PhysicalFamily
open Kpz.ThermalPressure

variable {F : PhysicalFamily Q site} {A : ∀ i, Rep G (F.rows i).Aux}

omit [NeZero d] in
theorem charts_spectrum (h : ∀ i, Chart (F.rows i) (A i) i D)
    (g : ∀ i, SwapChart (A i)) : ∃ T, F.spectrum T := by
  have aux (a s : ℕ) : ∃ x, SpectralData (F.row a s) x := by
    by_cases hb : a = 0 ∨ k ≤ a ∨ s = 0
    · exact ⟨0,.scalar (F.trivial _ _ hb) rfl⟩
    let i : RowIndex k := (⟨a-1,by omega⟩,s-1)
    have he : F.rows i = F.row a s := by
      simp only [rows,i]
      rw [Nat.sub_add_cancel (show 1 ≤ a by omega),Nat.sub_add_cancel (show 1 ≤ s by omega)]
    rw [← he]
    exact (h i).atoms (g i)
  choose T ht using aux
  exact ⟨T,ht⟩

theorem charts_fusion (h : ∀ i, Chart (F.rows i) (A i) i D)
    (g : ∀ i, SwapChart (A i)) :
    ∃ T, SourceModel site T (fun _ _ => 0) ∧
      SiteLaw F.rows (siteSource site T (fun _ _ => 0)) := by
  have : NeZero k := ⟨by have := site.1.isLt; omega⟩
  obtain ⟨T,ht⟩ := charts_spectrum h g
  exact ⟨T,ht.sourceModel,ht.siteLaw⟩

end Kpz.ThermalDefect.Slots.PhysicalFamily

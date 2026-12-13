module

public import Mbl.Heisenberg.Assembly.System

/-!
# Field dependence of the two interactions

Measurable choices of a cut in each cell can be made independently. A
core reads only its own and its left neighbor's choices. The residual
term at a cut also reads the choice one cell to the right.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {b : Grid} {w : Windows b} {u : ℝ} {r : ℕ} {mesh : Mesh u r}

lemma select_measurable {α X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α] {c : X → α}
    (f : α → X → Y) (hc : Measurable c) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => f (c x) x) := by
  intro S hS
  have he : (fun x => f (c x) x) ⁻¹' S = ⋃ i, c ⁻¹' {i} ∩ (f i ⁻¹' S) := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun i => (hc (measurableSet_singleton i)).inter (hf i hS)

lemma span_around {j k : ℤ} (h : k ≤ j+1) (h' : j ≤ k+1) : b.span (j-1) j ⊆ b.around k R := by
  intro z hz
  obtain ⟨hv,hl,hr⟩ := b.mem_span.mp hz
  exact b.mem_around.mpr ⟨hv,by unfold R; omega,by unfold R; omega⟩

lemma cell_around {j k : ℤ} (h : k-1 ≤ j) (h' : j ≤ k+1) : b.span j j ⊆ b.around k R := by
  intro z hz
  obtain ⟨hv,hl,hr⟩ := b.mem_span.mp hz
  exact b.mem_around.mpr ⟨hv,by unfold R; omega,by unfold R; omega⟩

lemma fields_near {j k : ℤ} (hj : j ∈ b.cells) (h : k ≤ j) (h' : j ≤ k+1) (i l : Fin w.t) :
    w.fields j i l ⊆ b.around k R :=
  (w.fields_inside j hj i l).trans (span_around (by omega) h')

namespace System

variable (D : w.System u mesh) (σ : Sample → w.Choice)
  (hσ : ∀ j, Measurable[localSpace field (b.span j j)] (fun ω => σ ω j))

include hσ

lemma E_local (k : ℤ) (hk : k ∈ b.cells) (s : Config b.volume) :
    Measurable[localSpace field (b.around k R)] (fun ω => D.E (σ ω) k ω s) := by
  let _ : MeasurableSpace Sample := localSpace field (b.around k R)
  simp only [E,dite_eq_left hk]
  refine select_measurable (fun i ω =>
    D.coreEnergy k hk i (σ ω k) ω s + w.middleEnergy k hk (σ ω k) ω s)
    ((hσ (k-1)).mono (localSpace_mono (cell_around le_rfl (by omega))) le_rfl) fun i => ?_
  refine select_measurable (fun j ω =>
    D.coreEnergy k hk i j ω s + w.middleEnergy k hk j ω s)
    ((hσ k).mono (localSpace_mono (cell_around (by omega) (by omega))) le_rfl) fun j => ?_
  have hsub := fields_near (w := w) hk le_rfl (by omega) i j
  exact (((D.sol k hk i j _).E_meas _).mono (localSpace_mono hsub) le_rfl).add
    ((local_energy_measurable _ _ _).mono (localSpace_mono
      ((w.middle_controls k i j).trans ((w.controls_fields k i j).trans hsub))) le_rfl)

lemma gate_local (k l : ℤ) (hl : k ≤ l) (hl' : l ≤ k+1) :
    Measurable[localSpace field (b.around k R)] (fun ω => D.gate (σ ω) l ω) := by
  let _ : MeasurableSpace Sample := localSpace field (b.around k R)
  by_cases he : l ∈ b.cells
  · simp only [gate,dite_eq_left he]
    refine select_measurable (fun i ω => D.localGate l he i (σ ω l) ω)
      ((hσ (l-1)).mono (localSpace_mono (cell_around (by omega) (by omega))) le_rfl) fun i => ?_
    refine select_measurable (fun j ω => D.localGate l he i j ω)
      ((hσ l).mono (localSpace_mono (cell_around (by omega) hl')) le_rfl) fun j => ?_
    exact (continuous_controlled _ _).measurable.comp (Measurable.of_eval fun z =>
      (D.sol l he i j z).U_meas.mono (localSpace_mono (fields_near he hl hl' i j)) le_rfl)
  · simp only [gate,dite_eq_right he]
    exact measurable_const

lemma remainder_local (k : ℤ) :
    Measurable[localSpace field (b.around k R)] (fun ω => D.remainder (σ ω) k ω) := by
  let _ : MeasurableSpace Sample := localSpace field (b.around k R)
  by_cases he : k ∈ b.cells ∧ k < b.n
  · simp only [remainder,dite_eq_left he]
    refine select_measurable (fun j ω => embed (w.cut_volume k he.1 j) ((D.red k j).F.op ω))
      ((hσ k).mono (localSpace_mono (cell_around (by omega) (by omega))) le_rfl) fun j => ?_
    exact (continuous_embed _).measurable.comp ((D.red k j).F.measurable.mono
      (localSpace_mono ((w.cut k j).sites_sub.trans
        ((w.cut_strip k he.1 j).trans (cell_around (by omega) (by omega))))) le_rfl)
  · simp only [remainder,dite_eq_right he]
    exact measurable_const

lemma P_local (k : ℤ) (_hk : k ∈ b.cells) :
    Measurable[localSpace field (b.around k R)] (fun ω => D.P (σ ω) k ω) := by
  let _ : MeasurableSpace Sample := localSpace field (b.around k R)
  have m := (D.gate_local σ hσ k k le_rfl (by omega)).mul
    (D.gate_local σ hσ k (k+1) (by omega) le_rfl)
  exact ((continuous_star.measurable.comp m).mul (D.remainder_local σ hσ k)).mul m

end System

end Mbl.Heisenberg.Rotation.Windows

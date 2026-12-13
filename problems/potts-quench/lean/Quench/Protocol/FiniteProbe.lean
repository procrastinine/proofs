module

public import Quench.Protocol.DetectorSchedule

/-!
# Stable detector tests for varying systems

The vector criterion for detector recovery follows from the field
expectation estimates alone. The schedule of real signed durations
may depend arbitrarily and continuously on the settings, as may
the preparing and driving strengths.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {Y κ ι : Type*} [TopologicalSpace Y] [Fintype κ]
    {c : Y → ℕ → κ → ℝ} {t : Y → ℕ → ℝ}
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    {ρ : ∀ i, Density (H i)} {σ : ∀ i, Y → Density (H i)}
    {X : ∀ i, κ → H i →ₗ[ℂ] H i} (hX : ∀ i j, (X i j).IsSymmetric)
    {K : κ → ℝ} {b : ℝ} {l : Filter ι}

theorem stable_detectorEcho (hc : Continuous c) (ht : Continuous t) (n : ℕ)
    (h : ∀ᶠ i in l, SourceBound (ρ i) (X i) K b)
    (hg : ∀ᶠ i in l, ∀ y, ∃ p, GibbsShift (ρ i) (σ i y) (field (X i) (c y 0)) (-1) p)
    (a : κ → ℝ) (s : ℝ) :
    Stable l (fun i y => detectorEcho (ρ i) (field_symmetric (hX i) a)
      (train (ρ i) (hX i) (c y) (t y) (σ i y).purify n) s) := by
  have he := stable_echo hX (σ := σ) (continuous_detectorControls hc n a)
    (continuous_detectorTimes ht n s) (n+2+n) h
    (by simpa only [detectorControls_initial] using hg)
  simp only [← trainEcho_eq,detector_schedule] at he
  exact he

theorem finite_probe [l.NeBot] (hc : Continuous c) (ht : Continuous t) (n : ℕ)
    (h : ∀ᶠ i in l, SourceBound (ρ i) (X i) K b)
    (hg : ∀ᶠ i in l, ∀ y, ∃ p, GibbsShift (ρ i) (σ i y) (field (X i) (c y 0)) (-1) p)
    (a : κ → ℝ) :
    Probe l (fun i y s => detectorEcho (ρ i) (field_symmetric (hX i) a)
      (train (ρ i) (hX i) (c y) (t y) (σ i y).purify n) s)
      (fun i y => detector (field (X i) a)
        (train (ρ i) (hX i) (c y) (t y) (σ i y).purify n)) := by
  obtain ⟨i₀,hi₀,hg₀⟩ := (h.and hg).exists
  have hq : 0 < 1-2*b := by linarith [hi₀.threshold]
  refine probe_of_vectors (fun i => Columns (Fin (Module.finrank ℂ (H i))) (H i))
    hq (half_pos hq) (stable_detectorEcho hX hc ht n h hg a) ?_
  intro x
  obtain ⟨M,hM,hc'⟩ := local_switches hc x n
  let D := drivenCap K b M M M
  let C := (∑ j, K j)*‖a‖
  let r := insertionScale K b M D M
  have hx := hc'.self_of_nhds
  obtain ⟨p,hp⟩ := hg₀ x
  have hu := hi₀.prepared_train (hX i₀) (t x) hx (hx.strength 0 (Nat.zero_le _)) hp n le_rfl
  have hd : 0 ≤ D := hu.nonnegative hi₀.faithful
  have hC : 0 ≤ C := (hi₀.field (hX i₀) a).nonnegative
  have hz : 0 ≤ probeCap D C b := le_max_of_le_left hd
  have hr : 0 ≤ r := hi₀.insertionScale_nonnegative hM hd hM
  refine ⟨_,hc',coherentScale (probeCap D C b) C b,displacementScale D C b,
    detectorScale (probeCap D C b) C b r,by unfold coherentScale; positivity,
    displacementScale_nonnegative hd hC b,?_⟩
  filter_upwards [h,hg] with i hi gi
  intro y hy s hs
  obtain ⟨q,hq'⟩ := gi y
  have hv := hi.prepared_train (hX i) (t y) hy (hy.strength 0 (Nat.zero_le _)) hq' n le_rfl
  exact (hi.field (hX i) a).vectorProbe hv hr (prepared_displacement (hX i) (t y) hi hy
    (hy.strength 0 (Nat.zero_le _)) hq') hs.1

end Quench.Protocol
end

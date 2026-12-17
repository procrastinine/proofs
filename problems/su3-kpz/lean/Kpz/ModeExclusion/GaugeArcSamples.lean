import Kpz.ModeExclusion.GaugeSampleCost

/-!
# A common time sample for the two endpoints and an unbounded sequence of grids

Distinct rapidities are only needed at the times where the quantum
and classical calculations are compared. The arc between them can
contain collisions.
-/
noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Fin n → Kernel ℝ Ω} [∀ i, IsMarkovKernel (κ i)]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} [NeZero (d-1)]

variable (J : ∀ i, JointRows hS (S.V.T i) (probe S i) (κ i))

variable {α : Type} [Fintype α] {l : α → RowLabel} {D h δ : ℝ}

structure ArcSample (C : Cutoff) (l : α → RowLabel) (f : Family e η)
    (σ : Sample (Point d m)) (h δ D : ℝ) : Prop where
  good : ∀ i : Fin σ.1, σ.2 i ∈ reliable C d e
  mesh : ∃ᶠ p : ℕ in atTop, ∀ᶠ U : ℝ in atTop, ∃ᶠ N : ℝ in atTop,
    OnMesh h p (fun s => Geometry (fun i => moved (labels l f σ i) s) U N ∧
      admissible J C e N s σ) ∧
    aggregate J C e N 0 σ ≤ δ ∧ aggregate J C e N h σ ≤ δ ∧
    ∑ k, aggregate J C e N (node h p k) σ ≤ D * (p+1:ℝ)

variable (C)

theorem arc_samples (hJ : ∀ i, (J i).Physical) (hP : S.h = swapM) :
    ∃ D : ℝ, 0 < D ∧ ∀ {α : Type} [Fintype α] {l : α → RowLabel} {h δ : ℝ},
    (∀ s ∈ Icc (0:ℝ) 1, ∃ B N : ℝ, Geometry (fun i => moved (l i) s) B N) →
    h ∈ Icc (0:ℝ) 1 → 0 < δ →
    ∃ (m : ℕ) (η : ℝ) (e : Fin m → ℝ) (f : Family e η) (σ : Sample (Point d m)),
      ArcSample J C l f σ h δ D := by
  obtain ⟨D,hD,hb⟩ := cost_budget C J hJ hP
  refine ⟨4*D,by positivity,?_⟩
  intro α _ l h δ hg hh hδ
  obtain ⟨m,hm,η,e,f,hf⟩ := hb hh (show 0 < δ/4 by positivity)
  let P (N s : ℝ) (σ : Sample (Point d m)) :=
    admissible J C e N s σ ∧ (∀ i : Fin σ.1, σ.2 i ∈ reliable C d e) ∧
      ∀ᶠ U : ℝ in atTop, ∀ M : ℝ, U ≤ M →
        Geometry (fun i => moved (labels l f σ i) s) U M
  have ht : ∃ σ, ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      OnMesh h p (fun s => P N s σ) ∧
      aggregate J C e N 0 σ ≤ 4 * (δ/4) ∧ aggregate J C e N h σ ≤ 4 * (δ/4) ∧
      ∑ k, aggregate J C e N (node h p k) σ ≤ 4*D*(p+1:ℝ) := by
    apply select_arc (μ:=ensemble C d f) hh hD (by positivity)
    filter_upwards [hf] with N hN
    refine ⟨hN.1,hN.2.1,?_⟩
    intro s hs
    obtain ⟨_,_,hx⟩ := hg s hs
    have ha : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
    obtain ⟨hi,hc,hm⟩ := hN.2.2 s hs
    refine ⟨hi,hc,?_⟩
    filter_upwards [hm,geometry_ae C f ha hx] with σ he he'
    exact ⟨he.1,he.2,he'⟩
  simp only [show 4 * (δ/4) = δ by ring] at ht
  obtain ⟨σ,hσ⟩ := ht
  refine ⟨m,η,e,f,σ,?_,hσ.mono ?_⟩
  · obtain ⟨_,hp⟩ := hσ.exists
    obtain ⟨_,hn⟩ := hp.exists
    exact hn.1.1.2.1
  intro p hp
  obtain ⟨_,hn⟩ := hp.exists
  have hu : ∀ᶠ U : ℝ in atTop, OnMesh h p (fun s => ∀ M : ℝ, U ≤ M →
      Geometry (fun i => moved (labels l f σ i) s) U M) :=
    OnMesh.eventually (hn.1.mono (fun _ h => h.2.2))
  filter_upwards [hu] with U hU
  apply (hp.and_eventually (eventually_ge_atTop U)).mono
  rintro N ⟨⟨hP,hc⟩,hN⟩
  exact ⟨⟨⟨hU.1 _ hN,hP.1.1⟩,⟨hU.2.1 _ hN,hP.2.1.1⟩,
    fun k => ⟨hU.2.2 k _ hN,(hP.2.2 k).1⟩⟩,hc⟩

end Kpz.Profile.Gauge.Shear

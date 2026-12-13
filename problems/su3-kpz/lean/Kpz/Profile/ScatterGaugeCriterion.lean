import Kpz.Profile.ScatterGaugeTrial

/-!
# A sufficient condition in finite row products

The condition below asks only for estimates at finite numbers of
classical labels and quantum rows. The same physical operators as in
the profile theorem realize all the required spectra simultaneously.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory ProbabilityTheory Kpz.LaxFamily
open scoped ComplexConjugate ProbabilityTheory Matrix.Norms.L2Operator
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Fin n → Kernel ℝ Ω} [∀ i, IsMarkovKernel (κ i)]
  {ι α β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] [Fintype γ]
  {l : ι → RowLabel} {L M : List ι} {N R K U : ℝ}
  {V T : (ι → Plane (Fin d)) → ι → Plane (Fin d)}
open Set Filter
open scoped Topology

variable (D : ∀ i, JointRows hS (S.V.T i) (probe S i) (κ i))

def Admits (R K ε : ℝ) (H : ℝ → ℝ) : Prop :=
  ∃ (ι α β γ : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (_ : Fintype α) (_ : Fintype β) (_ : Fintype γ) (_ : Nonempty α) (_ : Nonempty β)
    (l : ι → RowLabel) (a : ι → Fin (d-1)) (L M : List ι)
    (A : Observation α l R K L) (B : Observation β l R K M)
    (C : Cuts γ L M) (W : Tests d A B C),
      L.Perm M ∧ Separated l L ∧
      ∀ s ∈ Icc (0:ℝ) 1, Nonempty (Tests.Check D a W s (H s) ε)

def Travelling (G : ℝ → ℝ) : Prop :=
  ∃ (ν : ProbabilityMeasure ℝ) (K : ℝ), Integrable (fun z => z^2) (ν : Measure ℝ) ∧ 0 ≤ K ∧
    ∀ P R ε : ℝ, 1 ≤ P → 1 ≤ R → R ≤ P → 0 < ε →
      Admits D R K ε (packet ν (response G) P (R^2))

variable {D} {G H : ℝ → ℝ} {ε : ℝ}

theorem Admits.certified (h : Admits D R K ε H) :
    ∃ f : ℝ → ℝ, FromSlices (averageTrace S) R K f ∧
      ∀ s ∈ Icc (0:ℝ) 1, |f s - H s| ≤ ε := by
  obtain ⟨ι,α,β,γ,_,_,_,_,_,_,_,l,a,L,M,A,B,C,W,hp,hl,hc⟩ := h
  exact Tests.certified hp hl hc

theorem Travelling.moving (h : Travelling D G) : Moving G := by
  obtain ⟨ν,K,hν,hK,h⟩ := h
  apply moving_of_slices (averageTrace_cyclic S) hK hν
  intro P R hp hr hpr
  choose f hf he using (fun m : ℕ =>
    (h P R (1/((m:ℝ)+1)) hp hr hpr (by positivity)).certified)
  refine ⟨f,.of_forall hf,fun s hs => ?_⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hδ)] with m hm
  rw [Real.dist_eq]
  exact (he m s hs).trans_lt hm

theorem Travelling.fourier (h : Travelling D G)
    {q : Matrix (Fin d) (Fin d) ℂ} (hg : StrongLimit q G)
    (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) :
    IntegrableOn (frequencyResponse G) (Ioi 0) ∧
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧
      ∀ P : ℝ, 1 ≤ P → |response G P| ≤ A*P^(-2+δ) :=
  ⟨h.moving.integrable hg S.two_le hq h₀ ht, fun _ => h.moving.decay hg S.two_le hq h₀ ht⟩

open Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.CurrentBound Kpz.Setting

theorem simultaneous_physical (hS : IsDefiningSU S) (hP : S.h = swapM) :
    ∃ (κ : Fin n → Kernel ℝ Cut.PhaseCoordinates) (_ : ∀ i, IsMarkovKernel (κ i))
      (D : ∀ i, JointRows hS (S.V.T i) (probe S i) (κ i)), ∀ i, (D i).Physical := by
  choose κ hκ D hD using (fun i : Fin n => exists_physical hS hP (S.V.herm i)
    (Optical.basis_charge S i).2 (S.V.trace_T i))
  exact ⟨κ,hκ,D,hD⟩

end Kpz.Profile.Gauge

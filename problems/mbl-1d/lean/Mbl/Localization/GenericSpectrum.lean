module

public import Mbl.Localization.SpectralPolynomial

/-!
# Generic separation in the presence of arbitrary interactions

Take a finite set of random fields, each conditionally atomless. The
Hamiltonian and a probe may depend polynomially on the fields and
measurably on everything else. Suppose that moving along some line of
fields adds a multiple of a matrix with simple spectrum, whose eigenstates
the probe distinguishes. Then the same two properties hold almost surely
at the sampled fields. No bound on the interactions or on the sampled
field range is needed. This result concerns exact coincidences.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory Mbl.Memory Mbl.Probability Filter
open Function (Injective)
open scoped ENNReal Topology

namespace Generic

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The energies and the expectations of D both separate all columns
in every orthonormal eigenbasis of H. -/
def Separated (H D : Matrix K K ℂ) : Prop :=
  ∀ (U : Matrix K K ℂ) (E : K → ℝ), U ∈ unitary (Matrix K K ℂ) →
    coords U H = realDiag E → Injective E ∧ Injective (coords U D).diag

lemma separated_of_test {H D : Matrix K K ℂ} (ht : separationTest H D ≠ 0) :
    Separated H D := by
  intro U E hU hE
  obtain ⟨he, hd⟩ := (spectral_test hU (show coords U H =
    diagonal (fun i => (E i : ℂ)) from hE) D).mp ht
  exact ⟨fun i j hij => he (by simp only [hij]), hd⟩

lemma test_of_scaled {H D : Matrix K K ℂ} {t : ℂ} (hH : H.IsHermitian)
    (ht : separationTest (t • H) D ≠ 0) : separationTest H D ≠ 0 := by
  have hU := hH.eigenvectorUnitary.property
  have hE : coords (hH.eigenvectorUnitary : Matrix K K ℂ) H =
      diagonal (fun i => (hH.eigenvalues i : ℂ)) := coords_spectral hH
  have hs : coords (hH.eigenvectorUnitary : Matrix K K ℂ) (t • H) =
      diagonal (t • (fun i => (hH.eigenvalues i : ℂ))) := by
    rw [diagonal_smul, ← hE]
    simp only [coords, mul_smul_comm, smul_mul_assoc]
  obtain ⟨he, hd⟩ := (spectral_test hU hs D).mp ht
  exact (spectral_test hU hE D).mpr ⟨fun i j hij => he (by simp only [Pi.smul_apply, hij]), hd⟩

omit [DecidableEq K] in
private lemma measurable_of_entries {X : Type*} [MeasurableSpace X]
    {H D : X → Matrix K K ℂ}
    (hh : ∀ i j, Measurable (fun x => H x i j)) (hd : ∀ i j, Measurable (fun x => D x i j))
    (f : Matrix K K ℂ → Matrix K K ℂ → ℂ)
    (hc : Continuous (fun p : (K → K → ℂ) × (K → K → ℂ) =>
      f (Matrix.of p.1) (Matrix.of p.2))) :
    Measurable (fun x => f (H x) (D x)) := by
  have hm : Measurable (fun x => ((fun i j => H x i j), (fun i j => D x i j))) :=
    (Measurable.of_eval fun i => Measurable.of_eval (hh i)).prodMk
      (Measurable.of_eval fun i => Measurable.of_eval (hd i))
  exact hc.measurable.comp hm

lemma measurable_test {X : Type*} [MeasurableSpace X] {H D : X → Matrix K K ℂ}
    (hh : ∀ i j, Measurable (fun x => H x i j)) (hd : ∀ i j, Measurable (fun x => D x i j)) :
    Measurable (fun x => separationTest (H x) (D x)) := by
  refine measurable_of_entries hh hd separationTest ?_
  exact continuous_test (continuous_matrixOf.mpr continuous_fst)
    (continuous_matrixOf.mpr continuous_snd)

/-- A direction passing the test remains successful at sufficiently
large amplitude after adding any fixed matrix. -/
lemma test_witness {T D : Matrix K K ℂ} (A : Matrix K K ℂ) (ht : separationTest T D ≠ 0) :
    ∃ t : ℝ, ∀ H : Matrix K K ℂ, H.IsHermitian → H = A + (t : ℂ) • T →
      separationTest H D ≠ 0 := by
  have hc : Continuous (fun s : ℝ => separationTest ((s : ℂ) • A + T) D) :=
    continuous_test ((Complex.continuous_ofReal.smul continuous_const).add continuous_const)
      continuous_const
  have he : ∀ᶠ s : ℝ in 𝓝[>] 0, separationTest ((s : ℂ) • A + T) D ≠ 0 :=
    (hc.continuousAt (x := 0)).continuousWithinAt.eventually_ne (by simpa using ht)
  obtain ⟨s, hs, hpos⟩ := (he.and eventually_mem_nhdsWithin).exists
  have hn : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < s from hpos).ne'
  refine ⟨s⁻¹, fun H hH hEq => test_of_scaled (t := (s : ℂ)) hH ?_⟩
  rw [hEq, smul_add, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hn, one_smul]
  exact hs

variable {I : Type*} [DecidableEq I] {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
    {S : Finset I} {q : ℝ → ℝ≥0∞} {H D : (I → ℝ) → Matrix K K ℂ}

/-- Almost-sure separation under a finite random perturbation. The
witness direction can depend on the environment, even nonmeasurably. -/
theorem ae_separated (hμ : ∀ i ∈ S, ConditionalBound μ i q) (hq : q 0 = 0)
    (hH : ∀ x, (H x).IsHermitian) (hm : ∀ i j, Measurable (fun x => H x i j))
    (hd : ∀ i j, Measurable (fun x => D x i j)) (hp : MatrixLines S H) (hdp : MatrixLines S D)
    (hw : ∀ᵐ x ∂μ, ∃ T : Matrix K K ℂ, separationTest T (D x) ≠ 0 ∧
      ∀ t : ℝ, ∃ z, (∀ j ∉ S, z j = x j) ∧ H z = H x + (t : ℂ) • T ∧ D z = D x) :
    ∀ᵐ x ∂μ, Separated (H x) (D x) := by
  refine ((hp.test hdp).ae_ne (measurable_test hm hd) hμ hq ?_).mono fun _ h =>
    separated_of_test h
  filter_upwards [hw] with x ⟨T, ht, h⟩
  obtain ⟨t, ht'⟩ := test_witness (H x) ht
  obtain ⟨z, hz, hH', hd'⟩ := h t
  exact ⟨z, hz, hd'.symm ▸ ht' (H z) (hH z) hH'⟩

end Generic

end Mbl.Localization

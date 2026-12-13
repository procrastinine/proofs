module

public import Mbl.LateTime.Sensitivity

/-!
# Late-time fluctuations of the physical commutator

For any state, the scale of the tail bound is set by the purity.
The first theorem allows any sector decomposition respected by the
evolved observable. In particular it applies in a single space.
-/

@[expose] public section
noncomputable section

open Matrix MeasureTheory UnitAddTorus
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory Nonresonance

/-- Convergence of the average and a Gaussian upper density bound around it. -/
def Concentrates (F : ℝ → ℝ) (D : ℝ) : Prop :=
  ∃ m, HasMean F m ∧ ∀ r : ℝ, 0 < r →
    upperDensity {t | r ≤ |F t - m|} ≤ 2 * Real.exp (-(r^2 / D))

theorem Concentrates.at_mean {F : ℝ → ℝ} {D m : ℝ} (h : Concentrates F D)
    (hm : HasMean F m) {r : ℝ} (hr : 0 < r) :
    upperDensity {t | r ≤ |F t - m|} ≤ 2 * Real.exp (-(r^2 / D)) := by
  obtain ⟨m',hm',ht⟩ := h
  rw [tendsto_nhds_unique hm.tendsto hm'.tendsto]
  exact ht _ hr

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {H U A B ρ : Matrix ι ι ℂ} {E : ι → ℝ} {s : ι → κ}

lemma purity_pos (hρ : ρ.trace = 1) : 0 < frobeniusNorm ρ ^ 2 := by
  have hh := trace_frobenius ρ 1
  rw [mul_one, hρ, norm_one] at hh
  have hn : frobeniusNorm ρ ≠ 0 := by
    intro he
    rw [he, zero_mul] at hh
    exact not_le.mpr zero_lt_one hh
  exact sq_pos_of_ne_zero hn

lemma phaseMeasurement_derivative (ρ : Matrix ι ι ℂ) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    ∃ g, PhaseGradient (phaseMeasurement ρ A B) g ∧
      ∀ x, ∑ i, (g x i)^2 ≤ 1024 * Real.pi^2 * frobeniusNorm ρ ^ 2 := by
  obtain ⟨g,hg⟩ := phaseMeasurement_gradient ρ A B
  refine ⟨g,hg, fun x => ?_⟩
  apply (hg.chord_bound (by positivity) (phaseMeasurement_bound ρ ha hb) x).trans
  exact le_of_eq (by ring)

theorem independent_spreading [Fintype κ] [DecidableEq κ]
    (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (he : IndependentDifferences s E)
    (hi : ∀ i j, coords U A i j ≠ 0 → s i = s j)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hρ : 0 < frobeniusNorm ρ ^ 2) :
    Concentrates (fun t => stateExpectation ρ (commutatorSquare H A B t))
      (512 * Real.pi^2 * frobeniusNorm ρ ^ 2) := by
  have ha' : ‖coords U A‖ ≤ 1 := (coords_norm hU _).trans_le ha
  have hb' : ‖coords U B‖ ≤ 1 := (coords_norm hU _).trans_le hb
  obtain ⟨g,hg,hd⟩ := phaseMeasurement_derivative (coords U ρ) ha' hb'
  simp_rw [frobenius_coords _ hU] at hd
  have hi' := phaseMeasurement_invariant hi (coords U ρ) (coords U B)
  have hh := independent_real_phases s E he hg.continuous hi'
  simp_rw [phaseMeasurement_orbit hU hE] at hh
  refine ⟨_,hh, fun r hr => ?_⟩
  have ht := hg.independent_tail (by positivity) hd he hi' rfl hr
  simp_rw [phaseMeasurement_orbit hU hE] at ht
  rw [show r^2 / (512 * Real.pi^2 * frobeniusNorm ρ ^ 2) =
      2 * r^2 / (1024 * Real.pi^2 * frobeniusNorm ρ ^ 2) by ring]
  exact ht

/-- No Hermiticity or sign condition on the two contractions is needed. -/
theorem single_space_spreading (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (he : TraceRelations (fun _ => ()) E) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (hρ : ρ.IsHermitian) (ht : ρ.trace = 1) :
    Concentrates (fun t => stateExpectation ρ (commutatorSquare H A B t))
      (512 * Real.pi^2 * (ρ * ρ).trace.re) := by
  have hh := independent_spreading hU hE (s := fun _ => ()) he.relative
    (fun _ _ _ => rfl) ha hb (purity_pos ht)
  rwa [frobenius_trace, hρ.star_eq] at hh

theorem coset_spreading (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (he : TraceRelations s E) {p : Equiv.Perm ι} (hp : ∀ i, s (p i) = s i)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hρ : 0 < frobeniusNorm ρ ^ 2)
    {m : ℝ} (hm : ∀ x, cosetMean p (phaseMeasurement (coords U ρ) (coords U A) (coords U B)) x = m) :
    Concentrates (fun t => stateExpectation ρ (commutatorSquare H A B t))
      (2048 * Real.pi^2 * frobeniusNorm ρ ^ 2) := by
  have ha' : ‖coords U A‖ ≤ 1 := (coords_norm hU _).trans_le ha
  have hb' : ‖coords U B‖ ≤ 1 := (coords_norm hU _).trans_le hb
  obtain ⟨g,hg,hd⟩ := phaseMeasurement_derivative (coords U ρ) ha' hb'
  simp_rw [frobenius_coords _ hU] at hd
  have hh := (coset_invariant E p he hp hg.continuous).add (HasMean.const m)
  simp_rw [hm, sub_add_cancel, zero_add, phaseMeasurement_orbit hU hE] at hh
  refine ⟨m,hh, fun r hr => ?_⟩
  have ht := hg.coset_tail (by positivity) hd he hp hm hr
  simp_rw [phaseMeasurement_orbit hU hE] at ht
  rw [show 2048 * Real.pi^2 * frobeniusNorm ρ ^ 2 =
      2 * (1024 * Real.pi^2 * frobeniusNorm ρ ^ 2) by ring]
  exact ht

end Mbl.LateTime

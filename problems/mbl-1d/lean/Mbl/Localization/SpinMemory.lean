module

public import Mbl.Localization.Exchange
public import Mbl.Memory.Plateau

/-!
# Spin memory for the random-field exchange chain

All hopping amplitudes may be nonzero and independent of the length of
the chain. At any specified site, with probability bounded below uniformly
in the volume, the spin has small operator motion at every real time and
its infinite-temperature autocorrelation stays close to one. A common
choice of exact conserved signs gives these estimates at all good sites.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix MeasureTheory Filter Mbl.Memory Mbl.Memory.Ising Mbl.Probability
open scoped ENNReal Topology Matrix.Norms.L2Operator

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A traceless conserved sign close to the measured spin, with bounds for
every time and for the infinite-time Cesàro autocorrelation. -/
structure SpinMemory (H Z Q : Matrix κ κ ℂ) (ε : ℝ) : Prop where
  hermitian : Q.IsHermitian
  square : Q * Q = 1
  traceless : trace Q = 0
  conserved : Commute H Q
  distance : ‖Z - Q‖ ≤ ε
  motion : ∀ t, ‖orbit H Z t - Z‖ ≤ 2 * ε
  correlation : ∀ t, 1 - corr H Z t ≤ 2 * ε ^ 2
  average : ∃ P, Tendsto (meanCorr H Z) atTop (𝓝 P) ∧ 1 - P ≤ ε ^ 2

/-- Once the operator-norm comparison is available, all the time bounds
follow without any spacing hypothesis. -/
theorem spinMemory_of_close [Nonempty κ] {H Z Q : Matrix κ κ ℂ} {ε : ℝ}
    (hH : H.IsHermitian) (hZ : Z.IsHermitian) (hZZ : Z * Z = 1)
    (hQ : Q.IsHermitian) (hQQ : Q * Q = 1) (ht : trace Q = 0)
    (hc : Commute H Q) (hd : ‖Z - Q‖ ≤ ε) : SpinMemory H Z Q ε := by
  have hs := (hsSq_le_sq_opNorm (Z - Q)).trans (pow_le_pow_left₀ (norm_nonneg _) hd 2)
  refine ⟨hQ, hQQ, ht, hc, hd, fun t => ?_, fun t => ?_, plateau hH Z,
    meanCorr_tendsto_plateau hH hZ, (sign_plateau_deficit_le hH hZ hZZ hc).trans hs⟩
  · exact (all_time_motion hH.isSelfAdjoint _ hc t).trans
      (mul_le_mul_of_nonneg_left hd (by norm_num))
  · exact (corr_deficit_le_hsSq hH hZ hZZ hc t).trans
      (mul_le_mul_of_nonneg_left hs (by norm_num))

namespace Spin

variable {I : Type*} [DecidableEq I] [Fintype I] {p : I → ℤ} {i : I}
    {H A : Matrix I I ℝ} {M t ρ β s d : ℝ}

/-- Error in the conserved sign in terms of the geometric decay rate. -/
def spinError (d : ℝ) : ℝ := 32 * d / (1 - d)

theorem leakage_small {U : Modes H} (h : LocalizedAt p i U d)
    (hp : Function.Injective p) (hd : 0 ≤ d) (hd' : d < 1 / 17) : U.leakage i < 1 := by
  have h₁ : d < 1 := by linarith
  exact (h.leakage_bound hp hd h₁).trans_lt ((div_lt_iff₀ (sub_pos.mpr h₁)).mpr (by linarith))

/-- Deterministic transfer from a one-particle correlator bound to
many-body spin memory. -/
theorem memory_of_localized (hp : Function.Injective p) (ha : PathMatrix p H)
    {U : Modes H} (hl : LocalizedAt p i U d) (hd : 0 ≤ d) (hd' : d < 1 / 17) :
    SpinMemory (exchange H) (siteZ i) (dressedSpin hp U i) (spinError d) := by
  refine spinMemory_of_close (exchange_hermitian hp ha U) (siteZ_hermitian _)
    (siteZ_sq _) (dressedSpin_hermitian hp U i) (dressedSpin_sq hp U i)
    (dressedSpin_trace hp U i) (dressedSpin_conserved hp ha U i) ?_
  refine (dressedSpin_close hp U i (leakage_small hl hp hd hd')).trans ?_
  exact (mul_le_mul_of_nonneg_left (hl.leakage_bound hp hd (by linarith))
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by unfold spinError; ring)

export Mbl.Localization (modeBasis)

/-- A single family of commuting signed occupations for each sample. -/
def observable (hp : Function.Injective p) (hA : A.IsHermitian) (x : I → ℝ) (i : I) :
    Operator I := dressedSpin hp (modeBasis hA x) i

theorem observable_commute (hp : Function.Injective p) (hA : A.IsHermitian)
    (x : I → ℝ) (i j : I) : Commute (observable hp hA x i) (observable hp hA x j) :=
  dressedSpin_commute hp _ i j

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

/-- All-time many-body spin memory at fixed nonzero hopping strength,
uniformly in the chain length. The conditional concentration law allows
dependent fields, and neither spectral simplicity nor a spacing bound is assumed. -/
theorem exchange_memory (hμ : ∀ k, ConditionalBound μ k (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (hp : Function.Injective p) (ha : PathMatrix p A) (hA : A.IsHermitian)
    (ht : 0 < t) (ht' : t ≤ 1) (h : Hopping A (t ^ 2))
    (hb : failureRate ρ β s t < 1) (hd : decayRate M t < 1 / 17)
    (hm : ∀ᵐ x ∂μ, DiagonalBound A x M) (i : I) :
    let b := failureRate ρ β s t
    let ε := spinError (decayRate M t)
    μ {x | ¬ SpinMemory (exchange (A + diagonal x)) (siteZ i) (observable hp hA x i) ε} ≤
      ENNReal.ofReal (4 * b / (1 - b)) := by
  refine (measure_mono ?_).trans (anderson hμ hρ hs hsβ hp ha ht ht' h hb hm i)
  intro x hx
  exact ⟨modeBasis hA x, fun hl => hx
    (memory_of_localized hp (path_diagonal ha x) hl (decayRate_nonneg _ ht.le) hd)⟩

end Spin

end Mbl.Localization

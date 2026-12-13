module

public import Mbl.Heisenberg.Transfer.Relative
public import Mbl.Heisenberg.Transfer.LimitLaw
public import Mbl.Heisenberg.Transfer.States

/-!
# The transfer law on the infinite line

Only the difference of the two readings has to converge. A common
finite-volume error for all events gives a probability measure on ℤ.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Transfer

open Finset Matrix Mbl.Memory Mbl.Counting MeasureTheory Filter Locality
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical Topology

variable (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (ρ : LineState) (t : ℝ)

private lemma radius (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 4 * Real.exp (8*T) * (1/2:ℝ)^n < ε := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (4 * Real.exp (8*T))
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds he)).exists

def value (A : Set ℤ) :=
  limUnder atTop fun Λ => finite Λ W ω x (ρ.density Λ) t A

theorem law_exists :
    ∃ μ : Measure ℤ, IsProbabilityMeasure μ ∧ μ.real = value W ω x ρ t := by
  apply exists_law
  intro ε he
  obtain ⟨n,hn⟩ := radius |t| he
  let Λ := window x (x+1) n
  let U := propagator (H Λ W ω) (-t)
  refine ⟨Reading Λ × Reading Λ, inferInstance,
    fun z => joint (sector Λ x) (ρ.density Λ) U z.1 z.2,
    fun z => change z.1 z.2, fun z => joint_nonneg (ρ.positive Λ) U _ _, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    exact joint_normalized (projective Λ x) (ρ.normalized Λ)
      (propagator_unitary (H_selfAdjoint Λ W ω) (-t))
  · intro A
    rw [Fintype.sum_prod_type,abs_sub_comm]
    refine le_trans ?_ hn.le
    simpa only [show (2:ℝ)*2 = 4 by norm_num] using!
      (approximate W ω x ρ A).error n Λ (by exact le_rfl) t

/-- The signed increase in the count on the left of the cut. -/
def lineLaw : Measure ℤ := (law_exists W ω x ρ t).choose

instance lineLaw_probability : IsProbabilityMeasure (lineLaw W ω x ρ t) :=
  (law_exists W ω x ρ t).choose_spec.1

theorem line_tendsto (A : Set ℤ) :
    Tendsto (fun Γ => finite Γ W ω x (ρ.density Γ) t A) atTop
      (𝓝 ((lineLaw W ω x ρ t).real A)) := by
  rw [lineLaw,(law_exists W ω x ρ t).choose_spec.2]
  exact (approximate W ω x ρ A).tendsto t

theorem line_error (n : ℕ) {Γ : Finset ℤ} (h : window x (x+1) n ⊆ Γ) (A : Set ℤ) :
    |finite Γ W ω x (ρ.density Γ) t A - (lineLaw W ω x ρ t).real A| ≤
      4 * Real.exp (8*|t|) * (1/2:ℝ)^n := by
  rw [lineLaw,(law_exists W ω x ρ t).choose_spec.2]
  simpa only [show (2:ℝ)*2 = 4 by norm_num] using! (approximate W ω x ρ A).error n Γ h t

/-- A common radius works for every state, field, cut and event and
for all times in the specified compact interval. -/
theorem uniform (T ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, ∀ W ω x (ρ : LineState) (Γ : Finset ℤ), window x (x+1) n ⊆ Γ →
      ∀ t : ℝ, |t| ≤ T → ∀ A : Set ℤ,
        |finite Γ W ω x (ρ.density Γ) t A - (lineLaw W ω x ρ t).real A| < ε := by
  obtain ⟨n,hn⟩ := radius T he
  refine ⟨n,fun W ω x ρ Γ h t ht A => ((line_error W ω x ρ t n h A).trans ?_).trans_lt hn⟩
  gcongr

theorem wall_line (A : Set ℕ) :
    (lineLaw W ω x (wallState x) t).real {k : ℤ | k ≤ 0 ∧ (-k).toNat ∈ A} =
      (lineWallLaw W ω x t).real A := by
  have h := line_tendsto W ω x (wallState x) t {k : ℤ | k ≤ 0 ∧ (-k).toNat ∈ A}
  simp only [finite,wall_probability,Experiment.probability_eq] at h
  exact tendsto_nhds_unique h ((lineWallLaw_limit W ω x t).tendsto_at A)

end Mbl.Heisenberg.Transfer

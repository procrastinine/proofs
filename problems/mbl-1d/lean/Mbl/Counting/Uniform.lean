module

public import Mbl.Counting.Cut
public import Mbl.Limits.CutGrid

/-!
# A single disorder event for all charge measurements

The event describing a successful interval depends only on the disorder.
The conclusion is simultaneous for all matrix sizes, initial states,
charges and volumes for which a successful trial supplies a cut.
The bound on the failure probability uses only previous failures
at the same length.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Finset Matrix NormedSpace Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

open MeasureTheory Mbl.Limits
open Mbl.Limits.CutScale (miss)

universe v w

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : ℕ → ℕ → Set Ω} {l₀ : ℕ} {g b C α : ℝ}

/-- The rate b is the cost per site of finding an insulating interval.
The rate g is the attenuation exponent on a successful one. -/
def Available (s : ℕ → ℕ → Set Ω) (ω : Ω) (l₀ : ℕ) (g C : ℝ)
    {A : Type*} [CStarAlgebra A] (H M : A) : Prop :=
  ∀ l : ℕ, l₀ ≤ l → ∀ j : ℕ, ω ∈ s l j →
    Cut H M ((j+1 : ℝ) * l) (C * Real.exp (-g*l))

/-- A single exponential tail holds in arbitrary matrix sizes whenever
the successful trials in the sample provide the stated cuts. -/
def UniformBound (μ : Measure Ω) (s : ℕ → ℕ → Set Ω) (l₀ : ℕ) (g C α : ℝ) : Prop :=
    ∃ R : Ω → ℝ, Measurable R ∧ (∀ ω, 1 ≤ R ω) ∧
      (∃ c : ℝ, 0 < c ∧ Integrable (fun ω => Real.exp (c * R ω)) μ) ∧
      ∀ᵐ ω ∂μ, ∀ {K : Type v} {I : Type w} [Fintype K] [DecidableEq K] [Fintype I]
        {P : I → Matrix K K ℂ} {m : I → ℝ} {H σ : Matrix K K ℂ},
        Available s ω l₀ g C H (charge P m) → Projective P →
        σ.PosSemidef → trace σ = 1 → ∀ t u : ℝ,
        tail P m σ (propagator H (-t)) (R ω * (1+|t|)^α + u) ≤
          2 * Real.exp (-u)

theorem of_search (hg : 0 < g) (hb : 0 < b) (hC : 0 ≤ C)
    (hα : b/(g+b) < α)
    (hsearch : ∃ Y : Ω → ℝ, Measurable Y ∧ (∀ ω, 0 ≤ Y ω) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 1 ≤ u → μ.real {ω | u < Y ω} ≤ K * Real.exp (-u)) ∧
      ∀ᵐ ω ∂μ, ∀ l : ℕ, l₀ ≤ l →
        ∃ j : ℕ, ω ∈ s l j ∧ (j+1 : ℝ) * l ≤ Y ω * (l : ℝ)^2 * Real.exp (b*l)) :
    UniformBound μ s l₀ g C α := by
  obtain ⟨Y,hm,hy,⟨B,hB,ht⟩,ha⟩ := hsearch
  obtain ⟨D,hD,hpick⟩ := CutScale.select hg hb (show 0 ≤ 2 * C by positivity) hα l₀
  let R := fun ω => 1 + D * (1 + Y ω)
  refine ⟨R, measurable_const.add (measurable_const.mul (measurable_const.add hm)),
    fun ω => le_add_of_nonneg_right (mul_nonneg hD.le (by have := hy ω; positivity)), ?_, ?_⟩
  · have hi := CutScale.integrable_exp hm hB ht
      (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
    refine ⟨1 / (2 * D), by positivity, ?_⟩
    convert hi.const_mul (Real.exp ((1 + D)/(2*D))) using 1
    funext ω
    rw [← Real.exp_add]
    congr 1
    dsimp [R]
    field_simp
    ring
  · filter_upwards [ha] with ω hω
    intro K I _ _ _ P m H σ hc hp hσ htr t u
    let d := fun l : ℕ => Y ω * (l : ℝ)^2 * Real.exp (b*l)
    obtain ⟨l,hll,hbound⟩ := hpick (d := d) (hy ω) (fun _ _ => le_rfl) t
    obtain ⟨j,hj,hd⟩ := hω l hll
    apply (hc l hll j hj).tail_bound hp hσ htr t (R ω * (1+|t|)^α) u
    calc
      _ ≤ 2 * d l + 2 * C * |t| * Real.exp (-g*l) := by
        rw [show 2 * |t| * (C * Real.exp (-g*l)) =
          2 * C * |t| * Real.exp (-g*l) by ring]
        exact add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num)) le_rfl
      _ ≤ D * (1+Y ω) * (1+|t|)^α := hbound
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- The same measurable bound works simultaneously for all systems
on a given realization. Only the selection of the length uses time. -/
theorem uniform (hg : 0 < g) (hb : 0 < b) (hC : 0 ≤ C)
    (hα : b/(g+b) < α) (hl : 0 < l₀) (hs : ∀ l j, MeasurableSet (s l j))
    (hfail : ∀ l, l₀ ≤ l → ∀ j, μ.real (miss s l (j+1)) ≤
      (1 - Real.exp (-b*l)) * μ.real (miss s l j)) :
    UniformBound μ s l₀ g C α :=
  of_search hg hb hC hα (CutScale.grid hb hl hs hfail)

end Mbl.Counting

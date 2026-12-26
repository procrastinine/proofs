import Kpz.ModeExclusion.ProjectorWeight

/-!
# The two-outcome law in the infinite chain

The two block locations are fixed. Every expanding sequence of finite
open chains gives the same law. Since the finite chains have a common
finite set of outcomes once they contain both blocks, convergence
holds for all real test functions.
-/
noncomputable section
open Matrix Finset MeasureTheory Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
open Kpz.Yangian Kpz.Yangian.Periodic Kpz.LaxFamily Kpz.Experiment Kpz.ModeExclusion.Microscopic.Interval


lemma center_frame (M : ℕ) :
    ∀ᶠ z : ℕ in atTop, -(z:ℤ) ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ -(z:ℤ) + ((2*z+1 : ℕ):ℤ) := by
  filter_upwards [eventually_ge_atTop M] with z hz
  omega

lemma bulkWeight_nonneg (hh : qᴴ = q) (N t i j : ℕ)
    {x y : ℝ} (hx : x ∈ spinValues hh N) (hy : y ∈ spinValues hh N) :
    0 ≤ bulkWeight hh N t i j x y := by
  let f := fun p : ℝ × ℝ => if p.1 = x then (if p.2 = y then (1:ℝ) else 0) else 0
  have h := spinOutcomes_weighted hh (b:=fun z => -(z:ℤ)) (L:=fun z => 2*z+1)
    center_frame N t i j f
  have hg := ge_of_tendsto h (Eventually.of_forall fun z =>
    integral_nonneg (show 0 ≤ f by intro p; simp only [f]; split_ifs <;> norm_num))
  simpa [f,mul_ite,hx,hy] using hg

lemma bulkWeight_mass (hh : qᴴ = q) (N t i j : ℕ) :
    ∑ x ∈ spinValues hh N, ∑ y ∈ spinValues hh N, bulkWeight hh N t i j x y = 1 := by
  have h := spinOutcomes_weighted hh (b:=fun z => -(z:ℤ)) (L:=fun z => 2*z+1)
    center_frame N t i j (fun _ => 1)
  simp only [mul_one] at h
  apply tendsto_nhds_unique h
  apply (tendsto_const_nhds (x := (1:ℝ))).congr
  intro z
  let := spinOutcomes_prob hh N t i j (-(z:ℤ)) (2*z+1)
  simp

def bulkOutcomes (hh : qᴴ = q) (N t i j : ℕ) : Measure (ℝ × ℝ) :=
  ∑ x ∈ spinValues hh N, ∑ y ∈ spinValues hh N,
    ENNReal.ofReal (bulkWeight hh N t i j x y) • Measure.dirac (x,y)

instance bulkOutcomes_prob (hh : qᴴ = q) (N t i j : ℕ) :
    IsProbabilityMeasure (bulkOutcomes hh N t i j) := by
  constructor
  simp only [bulkOutcomes,sum_apply,smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  have h := congrArg ENNReal.ofReal (bulkWeight_mass hh N t i j)
  rw [ENNReal.ofReal_sum_of_nonneg
    (fun x hx => Finset.sum_nonneg fun y hy => bulkWeight_nonneg hh N t i j hx hy),
    ENNReal.ofReal_one] at h
  rw [← h]
  apply sum_congr rfl
  intro x hx
  rw [ENNReal.ofReal_sum_of_nonneg (fun y hy => bulkWeight_nonneg hh N t i j hx hy)]

lemma bulkOutcomes_integrable {E : Type*} [NormedAddCommGroup E] (hh : qᴴ = q) (N t i j : ℕ)
    (f : ℝ × ℝ → E) : Integrable f (bulkOutcomes hh N t i j) := by
  unfold bulkOutcomes
  exact integrable_finsetSum_measure.mpr fun _ _ =>
    integrable_finsetSum_measure.mpr fun _ _ =>
      (integrable_dirac (by finiteness)).smul_measure (by finiteness)

lemma integral_bulkOutcomes_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hh : qᴴ = q) (N t i j : ℕ)
    (f : ℝ × ℝ → E) :
    (∫ p, f p ∂bulkOutcomes hh N t i j) =
      ∑ x ∈ spinValues hh N, ∑ y ∈ spinValues hh N, bulkWeight hh N t i j x y • f (x,y) := by
  have hi := bulkOutcomes_integrable hh N t i j f
  unfold bulkOutcomes at *
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi)]
  apply sum_congr rfl
  intro x hx
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp
    (integrable_finsetSum_measure.mp hi x hx))]
  apply sum_congr rfl
  intro y hy
  simp [integral_dirac,ENNReal.toReal_ofReal (bulkWeight_nonneg hh N t i j hx hy)]

lemma integral_bulkOutcomes (hh : qᴴ = q) (N t i j : ℕ)
    (f : ℝ × ℝ → ℝ) :
    (∫ p, f p ∂bulkOutcomes hh N t i j) =
      ∑ x ∈ spinValues hh N, ∑ y ∈ spinValues hh N, bulkWeight hh N t i j x y * f (x,y) := by
  exact integral_bulkOutcomes_smul hh N t i j f

variable {b : ℕ → ℤ} {L : ℕ → ℕ}

theorem spinOutcomes_integral (hh : qᴴ = q)
    (hframe : ∀ M : ℕ, ∀ᶠ z in atTop, b z ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b z+L z)
    (N t i j : ℕ) (f : ℝ × ℝ → ℝ) :
    Tendsto (fun z => ∫ x, f x ∂spinOutcomes hh N t i j (b z) (L z)) atTop
      (𝓝 (∫ x, f x ∂bulkOutcomes hh N t i j)) := by
  rw [integral_bulkOutcomes]
  exact spinOutcomes_weighted hh hframe N t i j f

def spinProbability (hh : qᴴ = q) (N t i j : ℕ) (b : ℤ) (L : ℕ) :
    ProbabilityMeasure (ℝ × ℝ) :=
  ⟨spinOutcomes hh N t i j b L,spinOutcomes_prob ..⟩

def bulkProbability (hh : qᴴ = q) (N t i j : ℕ) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨bulkOutcomes hh N t i j,inferInstance⟩

theorem spinOutcomes_tendsto (hh : qᴴ = q)
    (hframe : ∀ M : ℕ, ∀ᶠ z in atTop, b z ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b z+L z)
    (N t i j : ℕ) :
    Tendsto (fun z => spinProbability hh N t i j (b z) (L z)) atTop
      (𝓝 (bulkProbability hh N t i j)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f =>
    spinOutcomes_integral hh hframe N t i j f

end Kpz.ModeExclusion.Microscopic

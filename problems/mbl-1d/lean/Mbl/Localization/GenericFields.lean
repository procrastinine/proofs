module

public import Mbl.Localization.GenericSpectrum
public import Mbl.Memory.Bounds
public import Mathlib.Algebra.Module.Submodule.Union

/-!
# Arbitrary interactions and a separating linear field

Suppose each pair of classical configurations can be distinguished
by some linear combination of the local fields. A single direction
then separates all pairs. The same direction can be tested after
adding arbitrary Hermitian interactions, including interactions
which depend on the exterior fields.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory Mbl.Memory Mbl.Probability
open Function (Injective update update_of_ne update_comp_eq_of_injective)
open scoped ENNReal

namespace Generic

variable {I J K : Type*} [Fintype K] [DecidableEq K]

/-- The local field couplings distinguish every pair of basis states. -/
def Distinguishes (L : (I → ℝ) →ₗ[ℝ] (K → ℝ)) : Prop :=
  ∀ i j, i ≠ j → ∃ x, L x i ≠ L x j

omit [DecidableEq K] in
theorem Distinguishes.direction {L : (I → ℝ) →ₗ[ℝ] (K → ℝ)} (h : Distinguishes L) :
    ∃ z, Injective (L z) := by
  classical
  let P := {p : K × K // p.1 ≠ p.2}
  let f : P → Module.Dual ℝ (I → ℝ) := fun p =>
    (LinearMap.proj p.val.1).comp L - (LinearMap.proj p.val.2).comp L
  have he (p : P) : ∃ x, f p x ≠ 0 := by
    obtain ⟨x, hx⟩ := h p.val.1 p.val.2 p.prop
    exact ⟨x, sub_ne_zero.mpr hx⟩
  obtain ⟨z, hz⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f he
  exact ⟨z, fun i j hij => by
    by_contra hn
    exact hz ⟨(i,j), hn⟩ (sub_eq_zero.mpr hij)⟩

variable [Fintype I] [DecidableEq I] [DecidableEq J]
    {σ : I ↪ J} {L : (I → ℝ) →ₗ[ℝ] (K → ℝ)} {A : (J → ℝ) → Matrix K K ℂ}

/-- An arbitrary interaction matrix plus a diagonal linear field. -/
def randomField (σ : I ↪ J) (A : (J → ℝ) → Matrix K K ℂ)
    (L : (I → ℝ) →ₗ[ℝ] (K → ℝ)) (x : J → ℝ) :=
  A x + realDiag (L (x ∘ σ))

/-- The interaction depends only on the fields outside the region. -/
def Exterior (σ : I ↪ J) (A : (J → ℝ) → Matrix K K ℂ) : Prop :=
  ∀ x y, (∀ j ∉ univ.map σ, x j = y j) → A x = A y

omit [Fintype K] [DecidableEq I] [DecidableEq J] in
lemma measurable_randomField (σ : I ↪ J) (L : (I → ℝ) →ₗ[ℝ] (K → ℝ))
    (ha : ∀ i j, Measurable (fun x => A x i j)) (i j : K) :
    Measurable (fun x => randomField σ A L x i j) := by
  have hp : Measurable (fun x : J → ℝ => x ∘ σ) :=
    Measurable.of_eval fun k => measurable_pi_apply (σ k)
  have hl := L.continuous_of_finiteDimensional
  have hc : Continuous (fun x => realDiag (L x) i j) := by
    by_cases he : i = j
    · subst j
      simp only [realDiag, diagonal_apply_eq]
      exact Complex.continuous_ofReal.comp ((continuous_apply i).comp hl)
    · simp only [realDiag, diagonal_apply_ne _ he]
      exact continuous_const
  exact (ha i j).add (hc.measurable.comp hp)

omit [Fintype K] [Fintype I] [DecidableEq I] [DecidableEq J] in
lemma shift_realDiag (L : (I → ℝ) →ₗ[ℝ] (K → ℝ)) (x z : I → ℝ) (t : ℝ) :
    realDiag (L (x + t • z)) = realDiag (L x) + (t : ℂ) • realDiag (L z) := by
  ext i j
  by_cases he : i = j <;> simp [realDiag, he]

lemma Exterior.lines (h : Exterior σ A) (L : (I → ℝ) →ₗ[ℝ] (K → ℝ)) :
    MatrixLines (univ.map σ) (randomField σ A L) := by
  apply matrixLines_of_affine
  intro j hj x
  obtain ⟨i, _, rfl⟩ := mem_map.mp hj
  refine ⟨A x + realDiag (L (update (x ∘ σ) i 0)), realDiag (L (Pi.single i 1)), fun t => ?_⟩
  have hae : A (update x (σ i) t) = A x := h _ _ fun k hk =>
    update_of_ne (show k ≠ σ i from fun he => hk (mem_map.mpr ⟨i, mem_univ _, he.symm⟩)) _ _
  have hu : update (x ∘ σ) i t = update (x ∘ σ) i 0 + t • Pi.single i (1 : ℝ) := by
    funext k
    by_cases he : k = i <;> simp [he]
  rw [randomField, hae, update_comp_eq_of_injective _ σ.injective, hu,
    shift_realDiag, add_assoc]

omit [Fintype K] [DecidableEq I] [DecidableEq J] in
lemma Exterior.shift (h : Exterior σ A) (L : (I → ℝ) →ₗ[ℝ] (K → ℝ))
    (x : J → ℝ) (z : I → ℝ) (t : ℝ) :
    ∃ y, (∀ j ∉ univ.map σ, y j = x j) ∧
      randomField σ A L y = randomField σ A L x + (t : ℂ) • realDiag (L z) := by
  let y := Function.extend σ (x ∘ σ + t • z) x
  have hy : ∀ j ∉ univ.map σ, y j = x j := by
    intro j hj
    exact Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hj (mem_map.mpr ⟨k, mem_univ _, hk⟩))
  have he : y ∘ σ = x ∘ σ + t • z := funext (σ.injective.extend_apply _ _)
  exact ⟨y, hy, by rw [randomField, h y x hy, he, shift_realDiag, randomField, add_assoc]⟩

variable {μ : Measure (J → ℝ)} [IsProbabilityMeasure μ] {q : ℝ → ℝ≥0∞}

/-- Every fixed observable D whose classical diagonal is injective
also distinguishes all energy eigenstates almost surely, even when the
interaction depends measurably on all the exterior fields. -/
theorem randomField_separated (hl : Distinguishes L)
    (hA : ∀ x, (A x).IsHermitian) (ha : ∀ i j, Measurable (fun x => A x i j))
    (he : Exterior σ A) (hμ : ∀ i, ConditionalBound μ (σ i) q) (hq : q 0 = 0)
    {D : Matrix K K ℂ} (hd : Injective D.diag) :
    ∀ᵐ x ∂μ, Separated (randomField σ A L x) D := by
  obtain ⟨z, hz⟩ := hl.direction
  have hp : MatrixLines (univ.map σ) (fun _ => D) :=
    matrixLines_of_affine fun _ _ _ => ⟨D, 0, fun _ => by simp⟩
  have hm : ∀ i ∈ univ.map σ, ConditionalBound μ i q := by
    rintro _ hi
    obtain ⟨i, _, rfl⟩ := mem_map.mp hi
    exact hμ i
  refine ae_separated hm hq (fun x => (hA x).add (realDiag_hermitian _))
    (measurable_randomField σ L ha) (fun _ _ => measurable_const) (he.lines L) hp ?_
  refine Filter.Eventually.of_forall fun x => ⟨realDiag (L z), ?_, fun t => ?_⟩
  · exact (diagonal_test _ D).mpr ⟨Complex.ofReal_injective.comp hz, hd⟩
  · obtain ⟨y, hy, hr⟩ := he.shift L x z t
    exact ⟨y, hy, hr, rfl⟩

end Generic

end Mbl.Localization

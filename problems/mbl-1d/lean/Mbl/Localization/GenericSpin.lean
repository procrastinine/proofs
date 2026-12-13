module

public import Mbl.Localization.GenericFields
public import Mbl.Jacobi.SpinLevels

/-!
# Arbitrary interactions between spin halves

The occupation fields distinguish classical spin strings. Almost surely
an arbitrary Hermitian interaction plus these fields has simple spectrum
on the full tensor product, even across symmetry sectors. For each pair
of different energy eigenstates at least one site has a different mean
occupation. The interaction can be any measurable function of the
outside fields.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory Mbl.Memory Mbl.Memory.Ising Mbl.Probability
open Function (Injective)
open scoped ENNReal

namespace Spin

variable {I J : Type*} [Fintype I] [DecidableEq I]

/-- The diagonal field map on all spin configurations. -/
def occupationField (I : Type*) [Fintype I] : (I → ℝ) →ₗ[ℝ] (Bits I → ℝ) where
  toFun := energy
  map_add' x y := by
    funext s
    simp only [energy, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases s i <;> simp
  map_smul' r x := by
    funext s
    simp only [energy, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by cases s i <;> simp

omit [DecidableEq I] in
@[simp]
lemma occupationField_apply (x : I → ℝ) : occupationField I x = energy x := rfl

omit [DecidableEq I] in
lemma energy_distinguishes (I : Type*) [Fintype I] :
    Generic.Distinguishes (occupationField I) := by
  classical
  intro a b hab
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  refine ⟨Pi.single i 1, ?_⟩
  have he (s : Bits I) : occupationField I (Pi.single i 1) s = if s i then 1 else 0 := by
    rw [occupationField_apply, energy, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [he, he]
  cases ha : a i <;> cases hb : b i <;> simp_all

lemma energy_bit (z : I → ℝ) :
    realDiag (energy z) = ∑ i, z i • bit i := by
  have he (i : I) : star (lower i) * lower i = bit i := by
    simp only [lower, star_ladder]
    exact ladder_diagonal (fun _ => 0) i true
  rw [← Mbl.Jacobi.exchange_diagonal]
  simp only [exchange, diagonal_apply, ite_smul, zero_smul, sum_ite_eq,
    mem_univ, ite_true, he]

/-- Every pair of eigenstates is distinguished by a local occupation. -/
def Marked (H : Operator I) : Prop :=
  ∀ (W : Operator I) (E : Bits I → ℝ), W ∈ unitary (Operator I) →
    coords W H = realDiag E → Injective E ∧
      ∀ a b, a ≠ b → ∃ i, coords W (bit i) a a ≠ coords W (bit i) b b

lemma marked_of_separated {H : Operator I} {z : I → ℝ}
    (h : Generic.Separated H (realDiag (energy z))) : Marked H := by
  intro W E hw he
  obtain ⟨hen, hd⟩ := h W E hw he
  refine ⟨hen, fun a b hab => ?_⟩
  by_contra! hh
  apply hab
  apply hd
  rw [energy_bit]
  simp only [Matrix.diag_apply, coords, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun w : ℂ => z i • w) (hh i)

variable [DecidableEq J] {μ : Measure (J → ℝ)} [IsProbabilityMeasure μ]
    {q : ℝ → ℝ≥0∞} {σ : I ↪ J} {A : (J → ℝ) → Operator I}

/-- Any prescribed set of weights with distinct subset sums detects
every eigenstate by a single weighted sum of occupation expectations. -/
theorem interacting_separation (hA : ∀ x, (A x).IsHermitian)
    (ha : ∀ i j, Measurable (fun x => A x i j)) (he : Generic.Exterior σ A)
    (hμ : ∀ i, ConditionalBound μ (σ i) q) (hq : q 0 = 0)
    {z : I → ℝ} (hz : Injective (energy z)) :
    ∀ᵐ x ∂μ, Generic.Separated (A x + realDiag (energy (x ∘ σ))) (realDiag (energy z)) := by
  have hd : Injective (realDiag (energy z)).diag := by
    rw [realDiag, diag_diagonal]
    exact Complex.ofReal_injective.comp hz
  exact Generic.randomField_separated (energy_distinguishes I) hA ha he hμ hq hd

/-- Full many-body simplicity and a distinguishing local observable
for each pair. The support of the random field law can be unbounded. -/
theorem interacting_marked (hA : ∀ x, (A x).IsHermitian)
    (ha : ∀ i j, Measurable (fun x => A x i j)) (he : Generic.Exterior σ A)
    (hμ : ∀ i, ConditionalBound μ (σ i) q) (hq : q 0 = 0) :
    ∀ᵐ x ∂μ, Marked (A x + realDiag (energy (x ∘ σ))) := by
  obtain ⟨z, hz⟩ := (energy_distinguishes I).direction
  exact (interacting_separation hA ha he hμ hq hz).mono fun _ hx => marked_of_separated hx

end Spin

end Mbl.Localization

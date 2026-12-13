module

public import Mbl.Localization.Mesh
public import Mbl.Jacobi.Deletion

/-!
# A simultaneous energy estimate on two disjoint regions

At a fixed energy, successive conditioning bounds the lower tail of a
principal determinant. To allow all energies at once, first sample a finite
mesh. Each entrance into a sublevel set on one region is unchanged by
resampling any field in the other. The degree bound for the number of
entrances then gives a probability estimate independent of the mesh.

-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

open Mbl.Jacobi Mbl.Probability Polynomial

variable {I : Type*} [DecidableEq I] [Fintype I]
    {S T : Finset I} {A B : Matrix I I ℝ}

/-- Principal determinant, computed with identity rows outside the set. -/
def principal (A : Matrix I I ℝ) (S : Finset I) (x : I → ℝ) (z : ℝ) : ℝ :=
  (activeRows (Matrix.scalar I z - A) S x).det

/-- This is exactly the characteristic polynomial of the compressed
matrix. Its degree is the number of sites retained. -/
theorem principal_eq (A : Matrix I I ℝ) (S : Finset I) (x : I → ℝ) (z : ℝ) :
    principal A S x z = ((A + diagonal x).submatrix (fun i : S => i.val)
      (fun i : S => i.val)).charpoly.eval z := by
  let E := Equiv.sumCompl (fun i => i ∈ S)
  let H := A + diagonal x
  let J := {i : I // i ∉ S}
  let W := activeRows (Matrix.scalar I z - A) S x
  let U : Matrix S S ℝ :=
    Matrix.scalar S z - H.submatrix (fun i : S => i.val) (fun i : S => i.val)
  let V : Matrix S J ℝ := W.submatrix (fun i : S => i.val) (fun i : J => i.val)
  have he : W.submatrix E E = Matrix.fromBlocks U V 0 1 := by
    ext (i | i) (j | j)
    · change W i.val j.val = U i j
      simp [W, U, H, activeRows, Matrix.scalar_apply, Matrix.diagonal_apply,
        sub_add_eq_sub_sub]
    · rfl
    · change W i.val j.val = 0
      have hn : j.val ≠ i.val := fun h => i.property (h ▸ j.property)
      simp [W, activeRows, i.property, Pi.single_apply, hn]
    · change W i.val j.val = (1 : Matrix J J ℝ) i j
      simp [W, activeRows, i.property, Pi.single_apply, Matrix.one_apply, ← Subtype.ext_iff,
        eq_comm]
  rw [Matrix.eval_charpoly]
  change W.det = U.det
  rw [← Matrix.det_submatrix_equiv_self E W, he, Matrix.det_fromBlocks_zero₂₁, det_one, mul_one]

/-- The classical fields enter a principal determinant only inside its set. -/
theorem principal_update {i : I} (hi : i ∉ S) (A : Matrix I I ℝ) (x : I → ℝ) (s z : ℝ) :
    principal A S (Function.update x i s) z = principal A S x z := by
  rw [principal, activeRows_update _ hi]
  rfl

theorem principal_measurable (A : Matrix I I ℝ) (S : Finset I) (δ z : ℝ) :
    MeasurableSet {x | |principal A S x z| < δ} :=
  measurableSet_lt (continuous_abs.comp (continuous_activeRows _ S).matrix_det).measurable
    measurable_const

theorem principal_continuous (A : Matrix I I ℝ) (S : Finset I) (x : I → ℝ) :
    Continuous (principal A S x) := by
  simp_rw [show principal A S x = _ from funext (principal_eq A S x)]
  exact Polynomial.continuous _

open scoped Classical in
theorem principal_starts (A : Matrix I I ℝ) (S : Finset I) (x : I → ℝ) (δ : ℝ) (F : Finset ℝ) :
    (F.filter (Start F (fun z => |principal A S x z| < δ))).card ≤ 2 * S.card + 1 := by
  simp_rw [principal_eq]
  simpa using polynomial_starts F ((A + diagonal x).submatrix (fun i : S => i.val)
    (fun i : S => i.val)).charpoly δ

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {ρ β s δ : ℝ}

/-- Probability cost of one principal determinant test. -/
def price (ρ β s δ : ℝ) (m : ℕ) : ℝ≥0∞ := ENNReal.ofReal (tailCost ρ β s ^ m * δ ^ s)

theorem entrance_test (hμ : ∀ i ∈ S, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β) (hδ : 0 < δ)
    (hst : Disjoint S T) (A B : Matrix I I ℝ) (F : Finset ℝ) (z : ℝ) :
    let E := {x | Start F (fun y => |principal B T x y| < δ) z}
    μ ({x | |principal A S x z| < δ} ∩ E) ≤ price ρ β s δ S.card * μ E := by
  refine (measure_mono ?_).trans (principal_det_inter (Matrix.scalar I z - A) S hμ hρ hs hsβ
    (start_measurable (principal_measurable B T δ) F z) ?_ hδ)
  · intro x h
    refine ⟨?_, h.2⟩
    change |principal A S x z| ≤ δ
    exact (show |principal A S x z| < δ from h.1).le
  · intro i hi x t
    simp only [Set.mem_ofPred_eq, principal_update (Finset.disjoint_left.mp hst hi)]

/-- A bound for two resonant regions at some common real energy. This
estimate applies to arbitrary deterministic real matrices. The regions
may have different shapes and sizes, and the fields may be dependent. -/
theorem pair_resonance (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β) (hδ : 0 < δ)
    (hst : Disjoint S T) (A B : Matrix I I ℝ) :
    μ {x | ∃ z, |principal A S x z| < δ ∧ |principal B T x z| < δ} ≤
      price ρ β s δ T.card * (2 * S.card + 1 : ℕ) +
      price ρ β s δ S.card * (2 * T.card + 1 : ℕ) := by
  exact pair_mesh (principal_measurable A S δ) (principal_measurable B T δ)
    (fun x => (isOpen_lt (principal_continuous A S x).abs continuous_const).inter
      (isOpen_lt (principal_continuous B T x).abs continuous_const))
    (fun F x => principal_starts A S x δ F) (fun F x => principal_starts B T x δ F)
    (entrance_test (fun i _ => hμ i) hρ hs hsβ hδ hst.symm B A)
    (entrance_test (fun i _ => hμ i) hρ hs hsβ hδ hst A B)

end Mbl.Localization

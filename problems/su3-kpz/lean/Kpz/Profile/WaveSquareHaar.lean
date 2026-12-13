module

public import Kpz.Profile.WaveSquareTop
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Haar unitary matrices

A full Haar matrix supplies a uniform direction without a measurable
choice of an orthonormal basis on the sample space. Right invariance
will allow a second rotation restricted to the complement of a fixed
family of columns.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix TopologicalSpace
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

abbrev Group (D : ℕ) := unitaryGroup (Fin D) ℂ

scoped instance measurable (D : ℕ) : MeasurableSpace (Group D) := borel _

scoped instance borelSpace (D : ℕ) : BorelSpace (Group D) := ⟨rfl⟩

scoped instance compact (D : ℕ) : CompactSpace (Group D) := by
  let R := Matrix (Fin D) (Fin D) ℂ
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : R) (‖(1:R)‖+1)).of_isClosed_subset isClosed_unitary
  intro A hA
  rw [Metric.mem_closedBall,dist_zero_right]
  have he := CStarRing.norm_star_mul_self (x:=A)
  rw [hA.1] at he
  nlinarith only [he,sq_nonneg (‖A‖-1/2)]

def whole (D : ℕ) : PositiveCompacts (Group D) :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

def haar (D : ℕ) : Measure (Group D) := Measure.haarMeasure (whole D)

instance probability (D : ℕ) : IsProbabilityMeasure (haar D) :=
  ⟨Measure.haarMeasure_self (K₀:=whole D)⟩

instance left (D : ℕ) : (haar D).IsMulLeftInvariant := by
  unfold haar
  infer_instance

instance right (D : ℕ) : (haar D).IsMulRightInvariant := by
  constructor
  intro U
  let ν := (haar D).map (· * U)
  have : IsProbabilityMeasure ν := ⟨by unfold ν; rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have he := Measure.haarMeasure_unique ν (whole D)
  have hu : ν (whole D) = 1 := measure_univ
  rw [hu,one_smul] at he
  exact he

variable {D : ℕ}

lemma unit (U : Group D) : U.valᴴ * U.val = 1 := U.property.1

@[fun_prop] lemma measurable_entry (i j : Fin D) :
    Measurable (fun U : Group D => U.val i j) := by
  apply Continuous.measurable
  exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

theorem column_of_left {m : MeasurableSpace (Group D)} [BorelSpace (Group D)]
    (μ : Measure (Group D)) [μ.IsMulLeftInvariant] (i : Fin D) :
    UnitaryLaw μ (fun U => U.val.col i) := by
  have hm : Measurable (fun U : Group D => U.val.col i) :=
    Measurable.of_eval fun j => by
      apply Continuous.measurable
      exact (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)
  refine ⟨hm,Filter.Eventually.of_forall (fun U => ?_),?_⟩
  · have hn := (columns_orthonormal.mp (unit U)).norm_eq_one i
    rw [← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (U.val.col i)),hn,one_pow]
  intro V hv
  let T : Group D := ⟨V,mem_unitaryGroup_iff'.mpr hv⟩
  change μ.map ((fun U : Group D => U.val.col i) ∘ (T * ·)) = _
  rw [← Measure.map_map hm (by fun_prop),map_mul_left_eq_self]

theorem column (i : Fin D) :
    UnitaryLaw (haar D) (fun U => U.val.col i) :=
  column_of_left (haar D) i

end Kpz.Profile.UniformColour.Certificate.Square.Rotation

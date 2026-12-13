import Kpz.Profile.ScatterCyclicSpace
import Kpz.Profile.ScatterExterior
import Kpz.Profile.ScatterColumns
import Kpz.Profile.ScatterTwoEigenvalues

/-!
# Concrete rectangular evaluation modules

Compressing a tensor power of exterior columns to its cyclic subspace
preserves the matrix-unit brackets and the adjoints. The compressed
vector is still normalized and satisfies the same weight equations.
This constructs each rectangular auxiliary space directly from the
fermionic exterior-power operators.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.LaxFamily

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}

namespace Primitive

variable (R : Primitive ι d a s)

lemma compressed_mul (i j k l : Fin d) :
    R.compressed i j * R.compressed k l = R.inclusionᴴ * (R.X i j * R.X k l) * R.inclusion := by
  change R.inclusionᴴ * R.X i j * R.inclusion * R.compressed k l = _
  rw [Matrix.mul_assoc, R.inclusion_compressed]
  simp only [Matrix.mul_assoc]

lemma compressed_herm : R.compressedᴴ = R.compressed := by
  apply Matrix.ext
  intro i j
  change (R.inclusionᴴ * R.X j i * R.inclusion)ᴴ = R.inclusionᴴ * R.X i j * R.inclusion
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, R.star_entry,
    Matrix.mul_assoc]

lemma compressed_brackets : Brackets R.compressed R.compressed := by
  intro i j k l
  rw [R.compressed_mul, R.compressed_mul, ← Matrix.sub_mul, ← Matrix.mul_sub,
    R.bracket i j k l, Matrix.mul_sub, Matrix.sub_mul]
  split_ifs <;> simp [compressed]

def vector := R.inclusionᴴ *ᵥ R.ξ

lemma vector_unit : star R.vector ⬝ᵥ R.vector = 1 := by
  rw [vector, dot_mulVec_conj, conjTranspose_conjTranspose, R.recover R.top_mem, R.unit]

instance nonempty_index : Nonempty R.Index := by
  by_contra he
  have : IsEmpty R.Index := not_nonempty_iff.mp he
  have hu := R.vector_unit
  simp [dotProduct] at hu

lemma vector_weight : RectangleVector a s R.compressed R.vector := by
  constructor
  · intro i hi j
    rw [vector, R.compressed_act _ _ R.top_mem, R.hw.outside i hi j, mulVec_zero]
  intro j hj i
  rw [vector, R.compressed_act _ _ R.top_mem, R.hw.inside j hj i]
  split
  · rw [mulVec_smul]
  rw [mulVec_zero]

lemma vector_cyclic : Cyclic R.compressed R.vector := by
  intro K hv hs v
  let W := R.generated ⊓ K.comap R.inclusionᴴ.mulVecLin
  have h₀ : R.ξ ∈ W := ⟨R.top_mem, hv⟩
  have hW : Stable W R.X := by
    intro i j w hw
    refine ⟨R.generated_stable i j _ hw.1, ?_⟩
    change R.inclusionᴴ *ᵥ R.X i j *ᵥ w ∈ K
    rw [← R.compressed_act i j hw.1]
    exact hs i j _ hw.2
  have h := R.generated_mem.mp (R.inclusion_mem v) W h₀ hW
  have ht : R.inclusionᴴ *ᵥ R.inclusion *ᵥ v ∈ K := h.2
  rwa [R.coordinates] at ht

def compress : RectangleModule R.Index d a s where
  X := R.compressed
  ξ := R.vector
  herm := R.compressed_herm
  bracket := R.compressed_brackets
  unit := R.vector_unit
  hw := R.vector_weight
  cyclic := R.vector_cyclic

end Primitive

def exteriorPower (ha : a ≤ d) (s : ℕ) :=
  (exteriorColumn (Fintype.equivFin (WIdx d a)).symm ha).columns s

abbrev RectangleBasis (ha : a ≤ d) (s : ℕ) := (exteriorPower ha s).Index

def exteriorRectangle (ha : a ≤ d) (s : ℕ) : RectangleModule (RectangleBasis ha s) d a s :=
  (exteriorPower ha s).compress

end Kpz.Profile.Scatter

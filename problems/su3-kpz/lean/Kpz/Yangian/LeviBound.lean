import Kpz.Yangian.LoweringSpan
import Kpz.Yangian.VectorWeight

/-!
# The Levi multiplicity bound

Write a vector in a tensor product as a rectangular matrix M.
Projection to a highest column x of the first factor gives a row
xᴴM on the second. If M is highest and xᴴM vanishes, contraction
with any lowering of x vanishes by the joint raising equation.
Cyclicity therefore proves injectivity. For any positive root
orthogonal to the first highest weight the lowering of x is zero,
so the image consists of Levi-highest rows on the second factor.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped ComplexOrder

namespace Kpz.Yangian.RootBasis

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
  {I J κ : Type*} [Fintype I] [Fintype J] [Fintype κ]
  {R : RootBasis V I J} {x : Matrix (Fin d) Unit ℂ} {ν μ : I → ℝ}
  {H : I → Matrix κ κ ℂ} {E : J → Matrix κ κ ℂ}

theorem HighestColumn.orthogonal (hx : R.HighestColumn ν x)
    (hV : V.cT ≠ 0) {i : J} (hi : R.values ν i = 0) : R.F i * x = 0 := by
  have he : R.linearH (fun a => R.w a i) * x = 0 := by
    rw [linearH, Matrix.sum_mul]
    simp only [Matrix.smul_mul, hx.cartan, smul_smul, mul_comm (R.w _ i : ℂ)]
    rw [← Finset.sum_smul]
    simp only [values] at hi
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, hi, Complex.ofReal_zero, zero_smul]
  have hc := congrArg (fun M : One d => M * x) (R.coroot_formula i)
  simp only [Matrix.smul_mul, he, smul_zero, ad_apply, Matrix.sub_mul, Matrix.mul_assoc,
    hx.raised, Matrix.mul_zero, sub_zero] at hc
  have hz := (smul_eq_zero.mp hc).resolve_left (by exact_mod_cast hV)
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [RootBrackets.F, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  exact (congrArg (fun M => xᴴ * M) hz).trans (Matrix.mul_zero _)

def tensorHighest (R : RootBasis V I J) (H : I → Matrix κ κ ℂ) (E : J → Matrix κ κ ℂ)
    (μ : I → ℝ) : Submodule ℂ (Matrix (Fin d) κ ℂ) where
  carrier := {M | (∀ i, R.E i * M + M * (E i)ᵀ = 0) ∧
    ∀ a, R.H a * M + M * (H a)ᵀ = (μ a : ℂ) • M}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    constructor
    · intro i
      rw [Matrix.mul_add, Matrix.add_mul, add_add_add_comm, hx, hy, zero_add]
    intro a
    rw [Matrix.mul_add, Matrix.add_mul, add_add_add_comm, hx', hy', smul_add]
  smul_mem' := by
    rintro z X ⟨hx,hx'⟩
    constructor
    · intro i
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hx, smul_zero]
    intro a
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hx', smul_comm]

def leviHighest (R : RootBasis V I J) (H : I → Matrix κ κ ℂ) (E : J → Matrix κ κ ℂ)
    (ν η : I → ℝ) : Submodule ℂ (Matrix Unit κ ℂ) where
  carrier := {y | (∀ i, R.values ν i = 0 → y * (E i)ᵀ = 0) ∧
    ∀ a, y * (H a)ᵀ = (η a : ℂ) • y}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    constructor
    · intro i hi
      rw [Matrix.add_mul, hx i hi, hy i hi, add_zero]
    intro a
    rw [Matrix.add_mul, hx', hy', smul_add]
  smul_mem' := by
    rintro z X ⟨hx,hx'⟩
    constructor
    · intro i hi
      rw [Matrix.smul_mul, hx i hi, smul_zero]
    intro a
    rw [Matrix.smul_mul, hx', smul_comm]

lemma Lowered.projection_zero {M : Matrix (Fin d) κ ℂ}
    (hm : ∀ i, R.E i * M + M * (E i)ᵀ = 0) (hz : xᴴ * M = 0)
    {A : One d} (h : R.Lowered x A) : Aᴴ * M = 0 := by
  induction h with
  | start c => rw [conjTranspose_mul, Matrix.mul_assoc, hz, Matrix.mul_zero]
  | zero => rw [conjTranspose_zero, Matrix.zero_mul]
  | add _ _ hi hj => rw [conjTranspose_add, Matrix.add_mul, hi, hj, add_zero]
  | smul z _ hi => rw [conjTranspose_smul, Matrix.smul_mul, hi, smul_zero]
  | lower i _ ih =>
    rw [RootBrackets.F, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, eq_neg_of_add_eq_zero_left (hm i), Matrix.mul_neg,
      ← Matrix.mul_assoc, ih, Matrix.zero_mul, neg_zero]

namespace HighestColumn

variable (hx : R.HighestColumn ν x) (hV : V.cT ≠ 0)
include hx hV

lemma levi_mem {M : Matrix (Fin d) κ ℂ} (hm : M ∈ R.tensorHighest H E μ) :
    xᴴ * M ∈ R.leviHighest H E ν (μ-ν) := by
  constructor
  · intro i hi
    have he := congrArg Matrix.conjTranspose (hx.orthogonal hV hi)
    rw [RootBrackets.F, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at he
    rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (hm.1 i), Matrix.mul_neg,
      ← Matrix.mul_assoc, he, Matrix.zero_mul, neg_zero]
  intro a
  have hc := congrArg Matrix.conjTranspose (hx.cartan a)
  rw [conjTranspose_mul, R.herm, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal] at hc
  rw [Matrix.mul_assoc, eq_sub_of_add_eq' (hm.2 a), Matrix.mul_sub, Matrix.mul_smul,
    ← Matrix.mul_assoc, hc, Matrix.smul_mul, Pi.sub_apply, Complex.ofReal_sub, sub_smul]

def leviMap (H : I → Matrix κ κ ℂ) (E : J → Matrix κ κ ℂ) (μ : I → ℝ) :
    R.tensorHighest H E μ →ₗ[ℂ] R.leviHighest H E ν (μ-ν) where
  toFun M := ⟨xᴴ * M.val, hx.levi_mem hV M.property⟩
  map_add' _ _ := Subtype.ext (Matrix.mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (Matrix.mul_smul _ _ _)

theorem leviMap_injective :
    Function.Injective (hx.leviMap hV H E μ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro M hm
  have he : xᴴ * M.val = 0 := congrArg Subtype.val hm
  have hh := (Lowered.all hx hV 1).projection_zero M.property.1 he
  rw [conjTranspose_one, Matrix.one_mul] at hh
  exact Subtype.ext hh

/-- The multiplicity in a tensor product is bounded by the
corresponding Levi multiplicity on the second site. -/
theorem levi_bound (H : I → Matrix κ κ ℂ) (E : J → Matrix κ κ ℂ) (μ : I → ℝ) :
    Module.finrank ℂ (R.tensorHighest H E μ) ≤ Module.finrank ℂ (R.leviHighest H E ν (μ-ν)) :=
  LinearMap.finrank_le_finrank_of_injective (hx.leviMap_injective hV)

end HighestColumn

end Kpz.Yangian.RootBasis

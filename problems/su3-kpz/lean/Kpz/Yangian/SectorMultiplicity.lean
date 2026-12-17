import Kpz.Yangian.LeviBound
import Kpz.Yangian.WeightSelection

/-!
# Comparing the number of sectors to a Levi multiplicity

Reshape one nonzero highest column in each sector to a rectangular
matrix. Orthogonal projections onto the sectors prove linear
independence, even if their highest weights coincide. The number of
sectors of a given weight is therefore at most the corresponding Levi
multiplicity on the second factor.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian.PairSpectrum

section Columns

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def reshape (b : ι × κ) : PairM ι κ →ₗ[ℂ] Matrix ι κ ℂ where
  toFun M := Matrix.of fun i j => M (i,j) b
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

def actTensor (A : PairM ι κ) : Matrix ι κ ℂ →ₗ[ℂ] Matrix ι κ ℂ where
  toFun X := Matrix.of fun i j => ∑ p, A (i,j) p * X p.1 p.2
  map_add' X Y := by ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' z X := by
    ext
    simp only [of_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum, mul_left_comm]

omit [DecidableEq ι] [DecidableEq κ] in
lemma act_reshape (A M : PairM ι κ) (b : ι × κ) :
    actTensor A (reshape b M) = reshape b (A * M) := by
  ext
  simp only [reshape, actTensor, LinearMap.coe_mk, AddHom.coe_mk, of_apply,
    Matrix.mul_apply, Prod.mk.eta]

lemma joint_reshape {d : ℕ} (A : One d) (B : Mat κ) (M : PairM (Fin d) κ)
    (b : Fin d × κ) :
    reshape b (joint A B * M) = A * reshape b M + reshape b M * Bᵀ := by
  rw [joint, add_mul, map_add]
  congr 1
  · ext i j
    simp [reshape, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  ext i j
  simp [reshape, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm]

end Columns

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
  {κ : Type*} [Fintype κ] [DecidableEq κ] {B : Rep G κ}
  {I J P : Type*} [Fintype I] [Fintype J] [Fintype P]
  {S : PairSpectrum V B J} {R : RootBasis V I P}
  {H : I → Mat κ} {E : P → Mat κ} {wt : J → I → ℝ}
  {x : Matrix (Fin d) Unit ℂ} {ν μ : I → ℝ}

namespace HighestSectors

variable (D : S.HighestSectors R H E wt)
include D

lemma sector_vector {j : J} (hj : wt j = μ) :
    ∃ M : R.tensorHighest H E μ, M.val ≠ 0 ∧ actTensor (S.P j) M.val = M.val ∧
      ∀ k, k ≠ j → actTensor (S.P k) M.val = 0 := by
  obtain ⟨X,hx,hj',he⟩ := D.source j
  have hn : ∃ b, reshape b X ≠ 0 := by
    by_contra! hz
    apply hx
    ext ⟨i,k⟩ b
    exact congrArg (fun M => M i k) (hz b)
  obtain ⟨b,hb⟩ := hn
  have hm : reshape b X ∈ R.tensorHighest H E μ := by
    constructor
    · intro i
      rw [← joint_reshape, he, map_zero]
    intro a
    rw [← joint_reshape, D.weight j X hj' he a, hj, map_smul]
  refine ⟨⟨_,hm⟩,hb,?_,?_⟩
  · exact (act_reshape _ _ _).trans (congrArg (reshape b) hj')
  intro k hk
  change actTensor _ (reshape b X) = _
  rw [act_reshape, ← hj', ← mul_assoc, S.orth k j hk, zero_mul, map_zero]

theorem multiplicity (μ : I → ℝ) :
    Nat.card {j // wt j = μ} ≤ Module.finrank ℂ (R.tensorHighest H E μ) := by
  classical
  let W := {j // wt j = μ}
  choose M hn hp hz using fun j : W => D.sector_vector j.property
  have hi : LinearIndependent ℂ M := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have he : (∑ k, c k • (M k).val) = 0 := by
      simpa only [map_sum, map_smul, map_zero, Submodule.subtype_apply] using
        congrArg (R.tensorHighest H E μ).subtype hc
    have hf := congrArg (actTensor (S.P j.val)) he
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem j (mem_univ j), map_smul,
      hp j] at hf
    · exact (smul_eq_zero.mp hf).resolve_right (hn j)
    intro k _ hk
    rw [map_smul, hz k j.val (fun h => hk (Subtype.ext h.symm)), smul_zero]
  rw [Nat.card_eq_fintype_card]
  exact hi.fintype_card_le_finrank

theorem levi_count (hV : V.cT ≠ 0) (hx : R.HighestColumn ν x) (μ : I → ℝ) :
    Nat.card {j // wt j = μ} ≤ Module.finrank ℂ (R.leviHighest H E ν (μ-ν)) :=
  (D.multiplicity μ).trans (hx.levi_bound hV H E μ)

end HighestSectors

end Kpz.Yangian.PairSpectrum

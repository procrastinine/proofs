import Kpz.ThermalCurrent.VertexLaurentFuse

/-!
# The Cauchy product of earlier rows

After taking a physical entry, each coefficient splits into the part
with zero degree on the last register and the part with positive
degree. The two pieces fit the centered moment estimate.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)


lemma coefficient_fuse (F : Row α γ) (G : Row β γ) (k : ℕ) :
    coeff k (fuse F G) = ∑ p ∈ range (k+1),
      Mixed.left α β γ (coeff (k-p) F) * Mixed.right α β γ (coeff p G) := by
  rw [fuse,PowerSeries.coeff_mul,← Finset.Nat.sum_antidiagonal_swap,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => Mixed.left α β γ (coeff b F) * Mixed.right α β γ (coeff a G))]
  apply sum_congr rfl
  intro i _
  rw [liftL,liftR,PowerSeries.coeff_map,PowerSeries.coeff_map]
  rfl

lemma fuse_blocks (A : PairM α γ) (B : PairM β γ) (i j : γ) :
    blkM (Mixed.left α β γ A * Mixed.right α β γ B) i j =
      ∑ w, blkM A i w ⊗ₖ blkM B w j := by
  have he (M N : PairM (α × β) γ) :
      blkM (M*N) i j = ∑ w, blkM M i w * blkM N w j := by
    ext a b
    simp only [blkM,Matrix.of_apply,Matrix.mul_apply,Matrix.sum_apply]
    rw [Fintype.sum_prod_type,Finset.sum_comm]
  rw [he]
  apply sum_congr rfl
  intro w _
  change auxHom _ _ (blkM A i w) * siteHom _ _ (blkM B w j) = _
  rw [auxHom_apply,siteHom_apply,← mul_kronecker_mul,mul_one,one_mul]

lemma fuse_append (F : Row α (Fin d)) {G : Row β (Fin d)} (hg : coeff 0 G = 1) :
    Append (coefficients F) (coefficients G) (coefficients (fuse F G)) := by
  intro k i j
  rw [coefficients,coefficient_fuse,sum_range_succ',add_comm,blkM_add,blkM_sum,
    Nat.sub_zero,hg,map_one,mul_one,Fintype.sum_prod_type]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro u _
  exact fuse_blocks _ _ _ _

lemma fuse_rotates {F : Row α γ} {G : Row β γ}
    {T : Mat α} {U : Mat β} {S : Mat γ}
    (hf : ∀ k, Commute (coeff k F) (pair T S))
    (hg : ∀ k, Commute (coeff k G) (pair U S)) (k : ℕ) :
    Commute (coeff k (fuse F G)) (pair (pair T U) S) := by
  rw [coefficient_fuse]
  exact Commute.sum_left _ _ _ fun p _ =>
    (left_commutes U (hf _)).mul_left (right_commutes T (hg _))

lemma join_rotates {M : PairM α γ} {N : PairM β γ}
    {T : Mat α} {U : Mat β} {S : Mat γ}
    (hm : Commute M (pair T S)) (hn : Commute N (pair U S)) :
    Commute (join M N) (pair (pair T U) S) :=
  (left_commutes U hm).mul_left (right_commutes T hn)

lemma join_unit {M : PairM α γ} {N : PairM β γ}
    (hm : Mᴴ * M = 1) (hn : Nᴴ * N = 1) : (join M N)ᴴ * join M N = 1 := by
  rw [join,conjTranspose_mul,left_adj,right_adj,← mul_assoc,mul_assoc _ _ (Mixed.left _ _ _ _),
    ← map_mul,hm,map_one,mul_one,← map_mul,hn,map_one]

lemma join_unit' {M : PairM α γ} {N : PairM β γ}
    (hm : M * Mᴴ = 1) (hn : N * Nᴴ = 1) : join M N * (join M N)ᴴ = 1 := by
  rw [join,conjTranspose_mul,left_adj,right_adj,← mul_assoc,mul_assoc _ _ (Mixed.right _ _ _ _),
    ← map_mul,hn,map_one,mul_one,← map_mul,hm,map_one]

end Laurent
end Kpz.ThermalCurrent

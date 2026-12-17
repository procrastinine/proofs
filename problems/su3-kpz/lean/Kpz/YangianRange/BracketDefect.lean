import Kpz.YangianRange.SliceCasimir
import Kpz.YangianRange.PairTransfer

/-!
# Comparing two ordered pairs on the same site

For nested simple symmetries subtract the two pairs in proportion
to their adjoint Casimirs. The bracket then vanishes. Consequently
the difference has twice the larger adjoint Casimir. Its variation
by an invariant bond has zero partial traces.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

namespace Tensor

variable {H : LieAlg n} {W : Rep H (Fin d)} {A : One d} {h : Two d} {b : ℂ}

def residual (V : Rep G (Fin d)) (W : Rep H (Fin d)) (A : One d) :=
  (H.Cadj:ℂ) • oriented V A - (G.Cadj:ℂ) • oriented W A

omit [NeZero d] in
lemma pair_two (X Y : One d) :
    pairSum d 2 X Y = toCfg (X ⊗ₖ Y) := by
  have h (j : Fin 2) : Iio j = if j = 1 then {0} else ∅ := by
    ext i; fin_cases i <;> fin_cases j <;> decide
  rw [pairSum_apply,Fin.sum_univ_two]
  simp only [h,show (0:Fin 2) ≠ 1 by decide,↓reduceIte,Finset.sum_empty,Matrix.zero_mul,
    zero_add,Finset.sum_singleton]
  rw [← toCfg_kron_one,← toCfg_one_kron,← toCfg_mul,← mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul]

omit [NeZero d] in
lemma ordered_two (V : Rep G (Fin d)) (A : One d) :
    ordered V A 2 = -Complex.I • toCfg (oriented V A) := by
  rw [ordered_pairSum,oriented_apply,coupling_ad]
  simp only [pair_two,toCfg_sum]

omit [NeZero d] in
lemma cfg_ad (X Y : Two d) : toCfg (adM X Y) = adM (toCfg X) (toCfg Y) := by
  rw [ad_apply,toCfg_sub,toCfg_mul,toCfg_mul,ad_apply]

omit [NeZero d] in
lemma cfg_total (X : One d) : toCfg (Yangian.total X) = sumSpin X 2 := by
  rw [total_apply,toCfg_add,toCfg_kron_one,toCfg_one_kron,sumSpin,Fin.sum_univ_two]

omit [NeZero d] in
lemma diagonal_pair (hi : lieImage V ≤ lieImage W) (ha : A ∈ lieImage V) :
    diagonalCas W (oriented V A) =
      ((2:ℂ)*H.Cadj) • oriented V A - (G.Cadj:ℂ) • oriented W A := by
  have he := ordered_action 2 hi ha
  simp only [ordered_two,map_smul,← Finset.smul_sum,smul_comm _ (-Complex.I),
    ← smul_sub] at he
  apply (reindexAlgEquiv ℂ ℂ (cfgEquiv d)).injective
  change toCfg _ = toCfg _
  simp only [diagonalCas,toCfg_sum,cfg_ad,cfg_total,toCfg_sub,toCfg_smul]
  exact smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) he

omit [NeZero d] in
lemma diagonal_residual (hi : lieImage V ≤ lieImage W) (ha : A ∈ lieImage V) :
    diagonalCas W (residual V W A) = ((2:ℂ)*H.Cadj) • residual V W A := by
  have he : diagonalCas W (residual V W A) =
      (H.Cadj:ℂ) • diagonalCas W (oriented V A) -
        (G.Cadj:ℂ) • diagonalCas W (oriented W A) := by
    simp only [diagonalCas,residual,map_smul,map_sub,Finset.sum_sub_distrib,Finset.smul_sum]
  rw [he,diagonal_pair hi ha,diagonal_pair (le_refl _) (hi ha),residual]
  simp only [mul_smul,two_smul,smul_sub,smul_add,smul_comm (H.Cadj:ℂ) (G.Cadj:ℂ)]
  abel

omit [NeZero d] in
lemma diagonal_variation (hi : lieImage V ≤ lieImage W) (ha : A ∈ lieImage V)
    (hh : Invariant W h) :
    diagonalCas W (adM h (residual V W A)) = ((2:ℂ)*H.Cadj) • adM h (residual V W A) := by
  calc
    _ = adM h (diagonalCas W (residual V W A)) := by
      rw [diagonalCas,diagonalCas,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc : Yangian.total (W.T i) * h = h * Yangian.total (W.T i) := (hh i).symm
      rw [ad_comm hc,ad_comm hc]
    _ = _ := by rw [diagonal_residual hi ha,map_smul]

end Tensor
end Kpz.Yangian.Range

import Kpz.YangianRange.SpinCasimir
import Kpz.YangianRange.Slice

/-!
# A spin probe of the diagonal Casimir

The Casimir acts on a partial trace by the commutator representation
on the output and the contragredient representation on the probe.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

namespace Tensor

variable {A : One d} {X : Two d}

def diagonalCas (V : Rep G (Fin d)) (X : Two d) :=
  ∑ i, adM (Yangian.total (V.T i)) (adM (Yangian.total (V.T i)) X)

omit [NeZero d] in
lemma slice_cas (ha : A ∈ lieImage V) (X : Two d) :
    slice (diagonalCas V X) A = V.cas (slice X A) + (G.Cadj : ℂ) • slice X A -
      (2:ℂ) • (∑ i, adM (V.T i) (slice X (adM (V.T i) A))) := by
  have he (i : Fin N) :
      slice (adM (Yangian.total (V.T i)) (adM (Yangian.total (V.T i)) X)) A =
      adM (V.T i) (adM (V.T i) (slice X A)) + slice X (adM (V.T i) (adM (V.T i) A)) -
      (2:ℂ) • adM (V.T i) (slice X (adM (V.T i) A)) := by
    rw [slice_action,slice_action,slice_action,map_sub,two_smul]
    abel
  have hh : slice (diagonalCas V X) A =
      ∑ i, slice (adM (Yangian.total (V.T i)) (adM (Yangian.total (V.T i)) X)) A := by
    change trL (diagonalCas V X * (A ⊗ₖ 1)) = ∑ i, trL (adM (Yangian.total (V.T i)) (adM (Yangian.total (V.T i)) X) * (A ⊗ₖ 1))
    rw [diagonalCas,Finset.sum_mul,trL_sum]
  simp only [hh,he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.smul_sum,
    ← map_sum,casimir ha,map_smul,cas_apply]

omit [NeZero d] in
lemma slice_vanish (hc : diagonalCas V X = ((2:ℂ)*G.Cadj) • X)
    (P : Module.End ℂ (One d))
    (hm : ∀ A ∈ lieImage V, ∀ B ∈ lieImage V, adM A (slice X B) = -adM B (P A))
    (ha : A ∈ lieImage V) : slice X A = 0 := by
  refine matched_zero P hm ?_ ha
  rw [← slice_cas ha,hc]
  change trL ((_ • X) * (A ⊗ₖ 1)) = _ • trL (X * (A ⊗ₖ 1))
  rw [Matrix.smul_mul,trL_smul]

end Tensor
end Kpz.Yangian.Range

import Kpz.YangianRange.Maximal

/-!
# Ordered products of two charges

Allow a different matrix on each leg of an ordered product. Total
spin acts on its two arguments by simultaneous commutation. The
ordered spin of a representation is a contraction of this bilinear
map.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

def pairSum (d L : ℕ) : One d →ₗ[ℂ] One d →ₗ[ℂ] Obs d L :=
  LinearMap.mk₂ ℂ (fun X Y => ∑ y : Fin L, (∑ x ∈ Iio y, loc x X) * loc y Y)
    (fun _ _ _ => by simp only [loc_add,Finset.sum_add_distrib,Matrix.add_mul])
    (fun _ _ _ => by simp only [loc_smul,← Finset.smul_sum,Matrix.smul_mul])
    (fun _ _ _ => by simp only [loc_add,Matrix.mul_add,Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [loc_smul,Matrix.mul_smul,Finset.smul_sum])

lemma pairSum_apply (X Y : One d) (L : ℕ) :
    pairSum d L X Y = ∑ y : Fin L, (∑ x ∈ Iio y, loc x X) * loc y Y := rfl

lemma ordered_pairSum (V : Rep G (Fin d)) (A : One d) (L : ℕ) :
    ordered V A L = -Complex.I • ∑ a, pairSum d L (adM (V.T a) A) (V.T a) := rfl

lemma rotate_pairSum (T X Y : One d) (L : ℕ) :
    adM (sumSpin T L) (pairSum d L X Y) =
      pairSum d L (adM T X) Y + pairSum d L X (adM T Y) := by
  simp only [pairSum_apply,map_sum,ad_mul,sumSpin,total_ad,Finset.sum_add_distrib]

lemma rotate_twice (T X Y : One d) (L : ℕ) :
    adM (sumSpin T L) (adM (sumSpin T L) (pairSum d L X Y)) =
      pairSum d L (adM T (adM T X)) Y + pairSum d L X (adM T (adM T Y)) +
      (2:ℂ) • pairSum d L (adM T X) (adM T Y) := by
  rw [rotate_pairSum,map_add,rotate_pairSum,rotate_pairSum,two_smul]
  abel

end Kpz.Yangian.Range

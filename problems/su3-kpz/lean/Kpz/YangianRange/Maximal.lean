import Kpz.YangianRange.CartanDefect
import Kpz.Yangian.Obstruction

/-!
# The Cartan test for an invariant interaction of any finite range

When the Lie image contains every traceless on-site symmetry, the
bracket of the root operators lies in that image and is orthogonal
to it. The Cartan test therefore follows from the commutator error
per unit length, even in one spin direction.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A : Obs d (m+1)} {I J : Type*} [Fintype I] [Fintype J]

/-- Every traceless symmetry of the sum of translates belongs to the Lie image. -/
def Maximal (V : Rep G (Fin d)) (A : Obs d (m+1)) : Prop :=
  ∀ M : One d, ntr M = 0 → SiteSymmetry A M → M ∈ lieImage V

lemma Maximal.orthogonal (hm : Maximal V A) {M : One d}
    (ht : ntr M = 0) (hs : SiteSymmetry A M) (ho : OrthLie V M) : M = 0 := by
  obtain ⟨z,hz⟩ := lieImage_star (hm M ht hs)
  apply eq_zero_of_re_ntr_conjTranspose_mul_self
  rw [← hz,ho.lc]
  rfl

theorem Maximal.cartan_zero (hm : Maximal V A) (R : RootBasis V I J) (hv : V.cT ≠ 0)
    (hi : SpinInvariant V A) (ht : LocalTest V A) (a b : I) :
    adM (R.K (R.w a)) (R.K (R.w b)) = 0 := by
  exact hm.orthogonal (by rw [ad_apply,ntr_sub,ntr_mul_comm,sub_self])
    (Coproduct.cartan_symmetry R hi ht a b) (R.bracket_orth hv _ _)

theorem Represents.commuting_root_operators {F : ∀ L, Obs d L} {y : Fin N → ℝ}
    (ha : Represents V A F) (hm : Maximal V A) (R : RootBasis V I J)
    (hv : V.cT ≠ 0) (hy : y ≠ 0) (ht : PairTest V F y) (u v : I → ℝ) :
    R.K (R.values u) * R.K (R.values v) = R.K (R.values v) * R.K (R.values u) := by
  have hb := hm.cartan_zero R hv ha.spin (ha.test_complex hy ht)
  rw [← sub_eq_zero,← ad_apply,R.K_values,R.K_values,ad_sum_left]
  simp only [ad_smul_left,map_sum,map_smul,hb,smul_zero,Finset.sum_const_zero]

end Kpz.Yangian.Range

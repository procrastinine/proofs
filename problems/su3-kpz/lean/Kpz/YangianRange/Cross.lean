import Kpz.YangianRange.RootAction
import Kpz.Yangian.Obstruction
import Kpz.YangianRange.BulkTest
import Kpz.Yangian.RootCasimir

/-!
# Cartan components across a cut

The skew root tensor evaluated on the spin sums of two intervals
is the cross term in the ordered spin of their concatenation.
A simultaneous infinitesimal rotation intertwines the one-site
and ordered actions.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

namespace Coproduct

variable {I J : Type*} [Fintype I] [Fintype J]

def across (d m n : ℕ) [NeZero d] : Two d →ₗ[ℂ] Obs d (m+n) where
  toFun X := ∑ i, ∑ j, ∑ a, ∑ b, X (i,a) (j,b) •
    tensor (spin d m (eu i j)) (spin d n (eu a b))
  map_add' X Y := by simp only [Matrix.add_apply,add_smul,sum_add_distrib]
  map_smul' z X := by
    simp only [Matrix.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_eq_mul,mul_smul]

lemma across_kron (m n : ℕ) (X Y : One d) :
    across d m n (X ⊗ₖ Y) = tensor (spin d m X) (spin d n Y) := by
  conv_rhs => rw [matrix_eq_sum_eu X,matrix_eq_sum_eu Y]
  simp only [across,LinearMap.coe_mk,AddHom.coe_mk,kronecker_apply,tensor_eq,map_sum,map_smul]
  simp only [Finset.sum_mul,Matrix.smul_mul]
  simp only [Finset.mul_sum,Matrix.mul_smul,Finset.smul_sum,smul_smul]

lemma across_skew (R : RootBrackets d J) (u : J → ℝ) (m n : ℕ) :
    across d m n (R.skew u) = cross R u m n := by
  simp only [RootBrackets.skew,RootBrackets.raised,RootBrackets.step,cross,RootBrackets.weighted,
    map_sub,map_sum,map_smul,flip_kron,across_kron]

omit [NeZero d] in
lemma covariance {X : One d} (hx : X ∈ lieImage V) (p : One d) (m : ℕ) :
    adM (spin d m X) (ordered V p m) = ordered V (adM X p) m := by
  obtain ⟨v,rfl⟩ := hx
  rw [V.lc_apply,map_sum,ad_sum_left,ad_sum_left,ordered_sum]
  simp only [map_smul,ad_smul_left,spin_apply,total_ordered,ordered_smul]

omit [NeZero d] in
lemma ordered_spin {X : One d} (hx : X ∈ lieImage V) (p : One d) (m : ℕ) :
    adM (ordered V p m) (spin d m X) = ordered V (adM p X) m := by
  rw [ad_skew,covariance hx,ad_skew X,← neg_one_smul ℂ (adM p X),ordered_smul,
    neg_one_smul,neg_neg]

variable (R : RootBasis V I J)

def internal (a : I) (m n : ℕ) : Obs d (m+n) :=
  front m n (ordered V (R.H a) m) + back m n (ordered V (R.H a) n)

lemma ordered_concat (a : I) (m n : ℕ) :
    ordered V (R.H a) (m+n) = internal R a m n +
      Complex.I • cross R.toRootBrackets (R.w a) m n := by
  rw [internal,← across_skew,R.skew_eq,map_neg,oriented_apply,coupling_ad,map_sum,
    smul_neg,split_ordered,neg_smul]
  simp only [across_kron,spin_apply]

lemma ad_parts (X M : Obs d m) (Y P : Obs d n) :
    adM (front m n X + back m n Y) (tensor M P) =
    tensor (adM X M) P + tensor M (adM Y P) := by
  have hl : adM (front m n X + back m n Y) (front m n M) = front m n (adM X M) := by
    rw [ad_apply,Matrix.add_mul,Matrix.mul_add,(commute_parts M Y).eq,
      add_sub_add_right_eq_sub,ad_apply,map_sub,front_mul,front_mul]
  have hr : adM (front m n X + back m n Y) (back m n P) = back m n (adM Y P) := by
    rw [ad_apply,Matrix.add_mul,Matrix.mul_add,(commute_parts X P).eq,
      add_sub_add_left_eq_sub,ad_apply,map_sub,back_mul,back_mul]
  rw [tensor_eq,ad_mul,hl,hr,tensor_eq,tensor_eq]

end Coproduct
end Kpz.Yangian.Range

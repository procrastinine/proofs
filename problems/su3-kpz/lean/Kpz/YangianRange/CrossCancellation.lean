import Kpz.YangianRange.BoundaryRoot

/-!
# Cancellation of mixed terms at an end

When the two boundary traces have the relative root weights of
Cartan directions, the mixed terms of their antisymmetric bracket
with the ordered spin cancel at either endpoint.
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
    {R : RootBasis V I J} {u v : J → ℝ} {P : J → One d}

lemma front_tensor (X A : Obs d m) (B : Obs d n) :
    adM (front m n X) (tensor A B) = tensor (adM X A) B := by
  rw [tensor_eq,ad_mul,ad_eq_zero (commute_parts X B).eq,Matrix.mul_zero,add_zero,tensor_eq]
  exact congrArg (· * back m n B) (pad_ad (by omega) X A)

lemma back_tensor (Y B : Obs d n) (A : Obs d m) :
    adM (back m n Y) (tensor A B) = tensor A (adM Y B) := by
  rw [tensor_eq,ad_mul,ad_eq_zero (commute_parts A Y).symm.eq,Matrix.zero_mul,zero_add,tensor_eq]
  exact congrArg (front m n A * ·) (pad_ad (by omega) Y B)

open RootBrackets

lemma SameWeight.left {X Y : Obs d m} (h : SameWeight u v X Y P) (Z : J → One d) (n : ℕ) :
    adM (front m n X) (weighted v (fun i => tensor (spin d m (P i)) (spin d n (Z i)))) =
      adM (front m n Y) (weighted u (fun i => tensor (spin d m (P i)) (spin d n (Z i)))) := by
  simp only [weighted,map_sum,map_smul,front_tensor]
  exact sum_congr rfl fun i _ => by rw [← (tensor_scale _).1,h i,(tensor_scale _).1]

lemma SameWeight.right {X Y : Obs d n} (h : SameWeight u v X Y P) (Z : J → One d) (m : ℕ) :
    adM (back m n X) (weighted v (fun i => tensor (spin d m (Z i)) (spin d n (P i)))) =
      adM (back m n Y) (weighted u (fun i => tensor (spin d m (Z i)) (spin d n (P i)))) := by
  simp only [weighted,map_sum,map_smul,back_tensor]
  exact sum_congr rfl fun i _ => by rw [← (tensor_scale _).2,h i,(tensor_scale _).2]

variable {a b : I}

lemma front_boundary (X Y : Obs d m)
    (he : SameWeight (R.w a) (R.w b) X Y R.E)
    (hf : SameWeight (R.w a) (R.w b) X Y R.F) (n : ℕ) :
    adM (front m n X) (ordered V (R.H b) (m+n)) -
      adM (front m n Y) (ordered V (R.H a) (m+n)) =
    front m n (adM X (ordered V (R.H b) m) - adM Y (ordered V (R.H a) m)) := by
  have hc : adM (front m n X) (cross R.toRootBrackets (R.w b) m n) =
      adM (front m n Y) (cross R.toRootBrackets (R.w a) m n) := by
    rw [cross,cross,map_sub,map_sub,he.left R.F n,hf.left R.E n]
  rw [ordered_concat,ordered_concat,map_add,map_add,map_smul,map_smul,hc,
    add_sub_add_right_eq_sub,internal,internal,map_add,map_add,
    ad_eq_zero (commute_parts X _).eq,ad_eq_zero (commute_parts Y _).eq,
    add_zero,add_zero,map_sub]
  unfold front
  rw [pad_ad (by omega),pad_ad (by omega)]

lemma back_boundary (X Y : Obs d n)
    (he : SameWeight (R.w a) (R.w b) X Y R.E)
    (hf : SameWeight (R.w a) (R.w b) X Y R.F) (m : ℕ) :
    adM (back m n X) (ordered V (R.H b) (m+n)) -
      adM (back m n Y) (ordered V (R.H a) (m+n)) =
    back m n (adM X (ordered V (R.H b) n) - adM Y (ordered V (R.H a) n)) := by
  have hc : adM (back m n X) (cross R.toRootBrackets (R.w b) m n) =
      adM (back m n Y) (cross R.toRootBrackets (R.w a) m n) := by
    rw [cross,cross,map_sub,map_sub,hf.right R.E m,he.right R.F m]
  rw [ordered_concat,ordered_concat,map_add,map_add,map_smul,map_smul,hc,
    add_sub_add_right_eq_sub,internal,internal,map_add,map_add,
    ad_eq_zero (commute_parts _ X).symm.eq,ad_eq_zero (commute_parts _ Y).symm.eq,
    zero_add,zero_add,map_sub]
  unfold back
  rw [pad_ad (by omega),pad_ad (by omega)]

end Coproduct
end Kpz.Yangian.Range

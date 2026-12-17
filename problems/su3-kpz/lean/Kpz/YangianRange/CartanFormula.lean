import Kpz.YangianRange.Cross

/-!
# The Cartan identity on an interval

The cross terms in the ordered bracket cancel because both weights
are evaluated on the same root. What remains is additive under
concatenation by the coproduct identity. On a single site the ordered
sum is empty, leaving precisely the on-site Cartan obstruction.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

namespace Coproduct

variable {I J : Type*} [Fintype I] [Fintype J] (R : RootBasis V I J)

lemma tensor_scale {A : Obs d m} {B : Obs d n} (z : ℂ) :
    tensor (z • A) B = z • tensor A B ∧ tensor A (z • B) = z • tensor A B := by
  simp only [tensor_eq,map_smul,Matrix.smul_mul,Matrix.mul_smul,and_self]

lemma mixed_root (a : I) (j : J) (m n : ℕ) :
    adM (internal R a m n) (tensor (spin d m (R.E j)) (spin d n (R.F j))) =
      (R.w a j:ℂ) •
        (tensor (ordered V (R.E j) m) (spin d n (R.F j)) -
          tensor (spin d m (R.E j)) (ordered V (R.F j) n)) := by
  have hf : R.F j ∈ lieImage V := lieImage_star (R.root j)
  rw [internal,ad_parts,ordered_spin (R.root _),ordered_spin hf,R.eig,R.eig_lower,
    ordered_smul,ordered_smul,(tensor_scale _).1,(tensor_scale _).2,neg_smul,smul_sub,
    sub_eq_add_neg]

lemma mixed_lower (a : I) (j : J) (m n : ℕ) :
    adM (internal R a m n) (tensor (spin d m (R.F j)) (spin d n (R.E j))) =
      (R.w a j:ℂ) •
        (tensor (spin d m (R.F j)) (ordered V (R.E j) n) -
          tensor (ordered V (R.F j) m) (spin d n (R.E j))) := by
  have hf : R.F j ∈ lieImage V := lieImage_star (R.root j)
  rw [internal,ad_parts,ordered_spin hf,ordered_spin (R.root _),R.eig,R.eig_lower,
    ordered_smul,ordered_smul,(tensor_scale _).1,(tensor_scale _).2,neg_smul,smul_sub,
    sub_eq_add_neg]
  exact add_comm ..

lemma mixed_symmetric (a b : I) (m n : ℕ) :
    adM (internal R a m n) (cross R.toRootBrackets (R.w b) m n) =
    adM (internal R b m n) (cross R.toRootBrackets (R.w a) m n) := by
  simp only [cross,RootBrackets.weighted,map_sub,map_sum,map_smul,mixed_root,mixed_lower]
  congr 1 <;> exact sum_congr rfl fun i _ => smul_comm _ _ _

omit [NeZero d] in
lemma bracket_sum (A B C D : Obs d L) (h : adM A D = adM C B) :
    adM (A + Complex.I • B) (C + Complex.I • D) = adM A C - adM B D := by
  have h₁ (X : Obs d L) :
      adM (A + Complex.I • B) X = adM A X + Complex.I • adM B X := by
    rw [ad_apply,ad_apply,ad_apply,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      smul_sub]
    abel
  rw [h₁,map_add,map_add,map_smul,map_smul,smul_add,smul_smul,Complex.I_mul_I,neg_smul,
    one_smul,h,ad_skew B C,smul_neg]
  abel

lemma internal_ad (a b : I) (m n : ℕ) :
    adM (internal R a m n) (internal R b m n) =
      front m n (adM (ordered V (R.H a) m) (ordered V (R.H b) m)) +
      back m n (adM (ordered V (R.H a) n) (ordered V (R.H b) n)) := by
  rw [internal,internal,ad_apply,ad_apply,ad_apply,map_sub,map_sub,front_mul,front_mul,
    back_mul,back_mul,Matrix.add_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    Matrix.mul_add,Matrix.mul_add,(commute_parts _ _).eq,(commute_parts _ _).eq]
  abel

def defect (a b : I) (n : ℕ) :=
  adM (rootSum R.toRootBrackets (R.w a) n) (rootSum R.toRootBrackets (R.w b) n) -
    adM (ordered V (R.H a) n) (ordered V (R.H b) n)

lemma defect_add (a b : I) (m n : ℕ) :
    defect R a b (m+n) = front m n (defect R a b m) + back m n (defect R a b n) := by
  rw [defect,ordered_concat,ordered_concat,bracket_sum _ _ _ _ (mixed_symmetric R a b m n),
    internal_ad,defect,defect,map_sub,map_sub]
  have h := coproduct (R.additive a) (R.additive b) m n
  rw [eq_sub_iff_add_eq.mpr h]
  abel
omit [NeZero d] in
lemma single_ordered (q : One d) : ordered V q 1 = 0 := by
  have hz : Iio (0:Fin 1) = ∅ := by ext i; simp
  rw [ordered_eq_sites,Fin.sum_univ_one,hz,sum_empty,smul_zero]

omit [NeZero d] in
lemma single_root (R : RootBrackets d J) (u : J → ℝ) :
    rootSum R u 1 = loc 0 (R.K u) := by
  simp only [rootSum,RootBrackets.K,RootBrackets.block,RootBrackets.weighted,
    spin_apply,sumSpin,Fin.sum_univ_one,loc_mul_loc,loc_sum,loc_smul]

omit [NeZero d] in
lemma defect_one (a b : I) :
    defect R a b 1 = sumSpin (adM (R.K (R.w a)) (R.K (R.w b))) 1 := by
  rw [defect,single_ordered,single_ordered,map_zero,sub_zero,single_root,single_root,
    sumSpin,Fin.sum_univ_one,ad_loc]

omit [NeZero d] in
lemma defect_empty (a b : I) : defect R a b 0 = 0 := by
  simp [defect,ordered_eq_sites,rootSum,RootBrackets.weighted,spin_apply,sumSpin]

theorem cartan_identity (a b : I) (n : ℕ) :
    adM (rootSum R.toRootBrackets (R.w a) n) (rootSum R.toRootBrackets (R.w b) n) -
      adM (ordered V (R.H a) n) (ordered V (R.H b) n) =
      sumSpin (adM (R.K (R.w a)) (R.K (R.w b))) n := by
  change defect R a b n = _
  induction n with
  | zero => simp [defect_empty,sumSpin]
  | succ n ih =>
    rw [defect_add R a b n 1,ih,defect_one,split_spin _ n 1]

end Coproduct
end Kpz.Yangian.Range

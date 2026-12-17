import Kpz.YangianRange.CartanFormula

/-!
# The root weights of a boundary variation

A single nonzero direction suffices for the difference criterion on
the complex Lie image. Simultaneous rotations and uniqueness of the
centered difference then determine the relative weights of the two
boundary commutators in any pair of Cartan directions.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Coproduct

variable {A : Obs d (m+1)} {F : ∀ L, Obs d L} {y : Fin N → ℝ}

def LocalTest (V : Rep G (Fin d)) (A : Obs d (m+1)) : Prop :=
  ∀ M ∈ lieImage V, Difference (adM A (ordered V M (m+1)))

theorem Represents.test_complex (ha : Represents V A F) (hy : y ≠ 0) (ht : PairTest V F y) :
    LocalTest V A := by
  obtain ⟨B,hB,hE,_⟩ := ha.test_witness hy ht
  rintro _ ⟨z,rfl⟩
  refine ⟨∑ a, z a • B a,?_,?_⟩
  · simp only [ntr_sum,ntr_smul,hB,mul_zero,sum_const_zero]
  rw [V.lc_apply,ordered_sum]
  simp only [map_sum,ordered_smul,map_smul,hE]

omit [NeZero d] in
lemma spin_image {X : Obs d L} (hs : SpinInvariant V X) {M : One d} (hm : M ∈ lieImage V) :
    Commute X (spin d L M) := by
  obtain ⟨z,rfl⟩ := hm
  rw [V.lc_apply,map_sum]
  simp only [map_smul,spin_apply]
  exact Commute.sum_right _ _ _ fun a _ => (hs a).smul_right _

namespace Coproduct

variable {I J : Type*} [Fintype I] [Fintype J] {R : RootBasis V I J}

lemma witness_rotate (hi : SpinInvariant V A) {H M : One d} (hm : M ∈ lieImage V)
    {B : Obs d m} (he : adM A (ordered V H (m+1)) = coboundary d m B) :
    coboundary d m (adM B (spin d m M)) = adM A (ordered V (adM H M) (m+1)) := by
  rw [← ordered_spin hm,ad_skew _ (spin d (m+1) M),map_neg,ad_comm (spin_image hi hm).eq,
    he,ad_skew B,map_neg,spin_apply,spin_apply,total_coboundary]

def SameWeight (u v : J → ℝ) (X Y : Obs d m) (P : J → One d) : Prop :=
  ∀ i, (v i:ℂ) • adM X (spin d m (P i)) = (u i:ℂ) • adM Y (spin d m (P i))

lemma same_weight {a b : I} (hi : SpinInvariant V A) {X Y : Obs d m}
    (hx : adM A (ordered V (R.H a) (m+1)) = coboundary d m X)
    (hy : adM A (ordered V (R.H b) (m+1)) = coboundary d m Y)
    {P : J → One d} (hp : ∀ i, P i ∈ lieImage V)
    (hw : ∀ i, (R.w b i:ℂ) • adM (R.H a) (P i) = (R.w a i:ℂ) • adM (R.H b) (P i)) :
    SameWeight (R.w a) (R.w b) X Y P := by
  intro i
  apply sub_eq_zero.mp
  apply centered_unique
  · rw [ntr_sub,ntr_smul,ntr_smul,ad_trace,ad_trace,mul_zero,mul_zero,sub_zero]
  rw [map_sub,map_smul,map_smul,witness_rotate hi (hp i) hx,witness_rotate hi (hp i) hy,
    ← map_smul,← map_smul,← ordered_smul,← ordered_smul,hw,sub_self]

lemma weights {a b : I} (hi : SpinInvariant V A) {X Y : Obs d m}
    (hx : adM A (ordered V (R.H a) (m+1)) = coboundary d m X)
    (hy : adM A (ordered V (R.H b) (m+1)) = coboundary d m Y) :
    SameWeight (R.w a) (R.w b) X Y R.E ∧ SameWeight (R.w a) (R.w b) X Y R.F := by
  constructor
  · apply same_weight hi hx hy R.root
    intro i
    rw [R.eig,R.eig]
    exact smul_comm _ _ _
  apply same_weight hi hx hy (P:=R.F) (fun i => lieImage_star (R.root i))
  intro i
  rw [R.eig_lower,R.eig_lower,neg_smul,neg_smul,smul_neg,smul_neg]
  exact congrArg Neg.neg (smul_comm _ _ _)

end Coproduct
end Kpz.Yangian.Range

import Kpz.YangianRange.Projected
import Kpz.ThermalVertex.SpinSymmetry

/-!
# The spin component of a bond

For any invariant bond, the partial trace against a spin generator
on the first leg transforms covariantly. When the adjoint has
multiplicity one this gives one scalar. The two-site test with
nonzero right side rules out zero immediately by a partial trace
of the test itself.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalVertex

variable {H : Two d} {b : ℂ} {σ : ℝ}

def slice (H : Two d) : Module.End ℂ (One d) where
  toFun X := trL (H * (X ⊗ₖ (1 : One d)))
  map_add' X Y := by rw [add_kronecker,Matrix.mul_add,trL_add]
  map_smul' c X := by rw [smul_kronecker,Matrix.mul_smul,trL_smul,RingHom.id_apply]

def Slice (V : Rep G (Fin d)) (H : Two d) (b : ℂ) : Prop :=
  ∀ a, slice H (V.T a) = b • V.T a

omit [NeZero d] in
lemma slice_action (T X : One d) (H : Two d) :
    slice (adM (Yangian.total T) H) X =
      adM T (slice H X) - slice H (adM T X) := by
  have hT (Z : Two d) : trL (adM (Yangian.total T) Z) = adM T (trL Z) := by
    rw [Yangian.total_apply]
    rw [ad_apply,ad_apply,Matrix.add_mul,Matrix.mul_add,trL_sub,trL_add,trL_add,
      trL_kron_one_comm,trL_one_kron_mul,trL_mul_one_kron,add_sub_add_left_eq_sub]
  change trL (adM (Yangian.total T) H * (X ⊗ₖ 1)) = adM T (trL (H * (X ⊗ₖ 1))) - trL (H * (adM T X ⊗ₖ 1))
  rw [← hT,ad_mul,Yangian.total_apply,ad_left,
    trL_add,add_sub_cancel_right]

omit [NeZero d] in
theorem covariant_slice (hi : Invariant V H) : Kpz.ThermalCurrent.Covariant V (slice H) := by
  intro a
  refine LinearMap.ext fun X => Eq.symm (sub_eq_zero.mp ?_)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← slice_action,Yangian.total_apply,ad_eq_zero (hi a).symm]
  change trL ((0 : Two d) * (X ⊗ₖ 1)) = 0
  rw [Matrix.zero_mul,← sub_self (0 : Two d),trL_sub,sub_self]

omit [NeZero d] in
lemma slice_exists (hs : SingleSpin V) (hi : Invariant V H) :
    ∃ b : ℂ, Slice V H b := by
  obtain ⟨b,hb⟩ := hs _ (covariant_slice hi)
  exact ⟨b,fun a => by simpa only [V.act_single] using hb (Pi.single a 1)⟩

omit [NeZero d] in
theorem slice_ad (H : Two d) (X Y : One d) :
    trL (adM H (X ⊗ₖ Y)) = adM (slice H X) Y := by
  have h : X ⊗ₖ Y = (X ⊗ₖ (1:One d)) * (1 ⊗ₖ Y) := by
    rw [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  have h' : X ⊗ₖ Y = ((1:One d) ⊗ₖ Y) * (X ⊗ₖ 1) := by
    rw [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [ad_apply,trL_sub]
  conv_lhs => lhs; rw [h,← Matrix.mul_assoc,trL_mul_one_kron]
  conv_lhs => rhs; rw [h',Matrix.mul_assoc,trL_one_kron_mul,trL_kron_one_comm]
  rfl

theorem Slice.nonzero (hb : Slice V H b) (hσ : σ ≠ 0) (a : Fin N) (ha : V.T a ≠ 0)
    (ht : Test V H σ (V.T a)) : b ≠ 0 := by
  intro e
  subst b
  have hz (c : Fin N) : slice H (adM (V.T c) (V.T a)) = 0 := by
    simp only [ad_apply (V.T c),V.comm,map_sum,map_smul,hb _,zero_smul,smul_zero,sum_const_zero]
  have he := congrArg trL (show adM H (adM (coupling V) (V.T a ⊗ₖ 1)) =
    (σ : ℂ) • (V.T a ⊗ₖ 1 - 1 ⊗ₖ V.T a) from ht)
  rw [coupling_ad,map_sum,trL_sum,trL_smul,trL_sub,trL_kron,trL_kron,V.ntr_T,
    ntr_one,zero_smul,one_smul,zero_sub] at he
  simp only [slice_ad,hz] at he
  simp only [ad_apply,Matrix.zero_mul,Matrix.mul_zero,sub_self,sum_const_zero] at he
  exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hσ) (neg_ne_zero.mpr ha) he.symm

omit [NeZero d] in
lemma trR_of_flip (X : Two d) : trR X = trL (Yangian.flip X) := by
  ext
  rfl

lemma Slice.left (hb : Slice V H b) (j : Fin n) (a : Fin N) :
    (siteMU j.castSucc).ptr (place j H * loc j.castSucc (V.T a)) =
      b • loc j.succ (V.T a) := by
  rw [← place_left,← place_mul,place_ptr_left,← loc_smul,← hb a]
  rfl

lemma Slice.right (hb : Slice V H b) (hf : Yangian.flip H = H) (j : Fin n) (a : Fin N) :
    (siteMU j.succ).ptr (place j H * loc j.succ (V.T a)) =
      b • loc j.castSucc (V.T a) := by
  rw [← place_right,← place_mul,place_ptr_right,trR_of_flip,map_mul,hf,flip_kron,
    ← loc_smul,← hb a]
  rfl

end Kpz.Yangian.Range

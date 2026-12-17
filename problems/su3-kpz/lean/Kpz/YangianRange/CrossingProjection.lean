import Kpz.YangianRange.CrossingSlope

/-!
# Recovering the centered insertion at infinite rapidity

The image of a difference of translates is closed under adjoints.
Hence its trace projection is defined on all joint matrices. Lifting
the projection to a centered insertion gives a linear inverse that
respects rotations of the spin.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

lemma cut_star (X : register d m) : (cut 1 X)ᴴ = cut 1 Xᴴ := by
  rw [cut_one,cut_one,conjTranspose_sub,pad_star,pad_star]

lemma cut_space (d m : ℕ) [NeZero d] :
    SelfAdjointSpace (LinearMap.range (cut (d:=d) (m:=m) 1)) := by
  rintro _ ⟨X,rfl⟩
  exact ⟨Xᴴ,(cut_star X).symm⟩

lemma cut_aux (m : ℕ) (T : One d) : cut 1 (aux m T) = 0 := by
  rw [cut_one,aux,pad_aux,pad_aux,sub_self]

def Fits (Y : register d (m+1)) (Z : register d m) : Prop :=
  trR Z = 0 ∧ ∀ X : register d m, trace (cut 1 Z * cut 1 X) = trace (Y * cut 1 X)

lemma fit (Y : register d (m+1)) : ∃ Z, Fits Y Z := by
  obtain ⟨P,hP⟩ := (cut_space d m).projection
  obtain ⟨Z,hz⟩ := hP.mem Y
  refine ⟨Z-aux m (trR Z),?_,fun X => ?_⟩
  · rw [trR_sub,tr_aux,sub_self]
  rw [map_sub,cut_aux,sub_zero,hz,hP.pair _ _ (LinearMap.mem_range_self _ _)]

lemma Fits.unique {Y : register d (m+1)} {Z W : register d m}
    (hz : Fits Y Z) (hw : Fits Y W) : Z = W := by
  have he : cut 1 Z = cut 1 W := by
    refine (cut_space d m).ext (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _) ?_
    rintro _ ⟨X,rfl⟩
    exact (hz.2 X).trans (hw.2 X).symm
  have h := cut_kernel (show cut 1 (Z-W) = 0 by rw [map_sub,he,sub_self])
  rw [trR_sub,hz.1,hw.1,sub_zero,map_zero] at h
  exact sub_eq_zero.mp h

def lift (d m : ℕ) [NeZero d] : register d (m+1) →ₗ[ℂ] register d m where
  toFun Y := (fit Y).choose
  map_add' Y Z := by
    refine (fit (Y+Z)).choose_spec.unique ⟨?_,fun X => ?_⟩
    · rw [trR_add,(fit Y).choose_spec.1,(fit Z).choose_spec.1,add_zero]
    rw [map_add,Matrix.add_mul,trace_add,(fit Y).choose_spec.2,(fit Z).choose_spec.2,
      Matrix.add_mul,trace_add]
  map_smul' c Y := by
    refine (fit (c • Y)).choose_spec.unique ⟨?_,fun X => ?_⟩
    · rw [trR_smul,(fit Y).choose_spec.1,smul_zero]
    rw [map_smul,smul_mul_assoc,trace_smul,(fit Y).choose_spec.2,
      smul_mul_assoc,trace_smul,RingHom.id_apply]

lemma lift_fits (Y : register d (m+1)) : Fits Y (lift d m Y) := (fit Y).choose_spec

lemma lift_cut (X : register d m) : lift d m (cut 1 X) = X - aux m (trR X) := by
  refine (lift_fits _).unique ⟨?_,fun Z => ?_⟩
  · rw [trR_sub,tr_aux,sub_self]
  rw [map_sub,cut_aux,sub_zero]

lemma cut_lift (X : register d m) : cut 1 (lift d m (cut 1 X)) = cut 1 X := by
  rw [lift_cut,map_sub,cut_aux,sub_zero]

lemma orthogonal {Y : register d (m+1)} (hy : lift d m Y = 0) {X : register d m}
    (he : cut 1 X = Y) : Y = 0 := by
  rw [← he] at hy ⊢
  rw [← cut_lift X,hy,map_zero]

lemma lift_ad (D : register d (m+1)) (B : register d m)
    (hc : ∀ X : register d m, adM D (cut 1 X) = cut 1 (adM B X))
    (ht : ∀ Z, trR Z = 0 → trR (adM B Z) = 0) (Y : register d (m+1)) :
    lift d m (adM D Y) = adM B (lift d m Y) := by
  refine (lift_fits _).unique ⟨ht _ (lift_fits _).1,fun X => ?_⟩
  rw [← hc,← neg_inj,← trace_ad,← trace_ad,hc,(lift_fits Y).2]

end Kpz.Yangian.Range.Crossing

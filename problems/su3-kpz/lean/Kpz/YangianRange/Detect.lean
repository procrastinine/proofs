import Kpz.YangianRange.Projected

/-!
# Probing the two ends with a spin generator

If the new endpoint of an attached bond is paired against a spin
matrix and traced out, its remaining leg acts by the commutator with
that spin matrix. This identifies the endpoint action without any
basis for the other irreducible summands of the bond.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

def ReadsLeft (V : Rep G (Fin d)) (h : Obs d 2) (b : ℂ) : Prop :=
  ∀ a, (siteMU (0:Fin 2)).ptr (h * loc 0 (V.T a)) = b • loc 1 (V.T a)

def ReadsRight (V : Rep G (Fin d)) (h : Obs d 2) (b : ℂ) : Prop :=
  ∀ a, (siteMU (1:Fin 2)).ptr (h * loc 1 (V.T a)) = b • loc 0 (V.T a)

structure Detects (V : Rep G (Fin d)) (h : Obs d 2) (b : ℂ) : Prop where
  ne : b ≠ 0
  left : ReadsLeft V h b
  right : ReadsRight V h b

variable {h : Obs d 2} {b : ℂ}

lemma read_pad {i j : Fin L} {u v : Fin m} {Z : Obs d m} {P Q : One d}
    (hp : o + m ≤ L) (hi : i.val = o+u.val) (hj : j.val = o+v.val)
    (hr : (siteMU u).ptr (Z * loc u P) = b • loc v Q) :
    (siteMU i).ptr (padL d 0 L o m Z * loc i P) = b • loc j Q := by
  rw [← padL_loc hp 0 _ i hi,← padL_mul hp,ptr_pad hp _ i hi,hr,map_smul,
    padL_loc hp 0 _ j hj]

omit [NeZero d] in
lemma read_ad {i : Fin L} {X Y : Obs d L} (hy : (siteMU i).Comm Y) (Q : One d) :
    (siteMU i).ptr (adM X Y * loc i Q) =
      adM ((siteMU i).ptr (X * loc i Q)) Y := by
  rw [ad_apply,Matrix.sub_mul,MU.ptr_sub,Matrix.mul_assoc,
    comm_loc_iff i hy Q,← Matrix.mul_assoc,Matrix.mul_assoc Y,
    MU.ptr_mul_right _ hy,MU.ptr_mul_left _ hy,ad_apply]

lemma probe_left {P Q : One d}
    (hr : (siteMU (0:Fin 2)).ptr (h * loc 0 P) = b • loc 1 Q) (A : Obs d (m+1)) :
    (siteMU (0:Fin (m+2))).ptr (dLeft h m A * loc 0 P) =
      b • suffixPad (adM (loc 0 Q) A) := by
  let j : Fin (m+2) := ⟨1,by omega⟩
  have hj : j.val = 1 := rfl
  have hy : (siteMU (0:Fin (m+2))).Comm (suffixPad A) := pad_after _ _ (by simp)
  rw [dLeft_apply,read_ad hy,read_pad (by omega) (by simp) (by simp [hj]) hr (j:=j),
    ad_apply,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,← ad_apply]
  unfold suffixPad
  rw [← pad_ad (by omega),padL_loc (by omega) 0 _ j (by simp [hj])]

lemma ReadsLeft.probe (hr : ReadsLeft V h b) (A : Obs d (m+1)) (a : Fin N) :
    (siteMU (0:Fin (m+2))).ptr (dLeft h m A * loc 0 (V.T a)) =
      b • suffixPad (adM (loc 0 (V.T a)) A) := probe_left (hr a) A

lemma ReadsRight.probe (hr : ReadsRight V h b) (A : Obs d (m+1)) (a : Fin N) :
    (siteMU (Fin.last (m+1))).ptr (dRight h m A * loc (Fin.last (m+1)) (V.T a)) =
      -(b • prefixPad (adM (loc (Fin.last m) (V.T a)) A)) := by
  let j : Fin (m+2) := ⟨m,by omega⟩
  have hj : j.val = m := rfl
  have hy : (siteMU (Fin.last (m+1))).Comm (prefixPad A) := pad_before _ _ (by simp)
  rw [dRight_apply,Matrix.neg_mul,MU.ptr_neg,read_ad hy,
    read_pad (by omega) (by simp) (by simp [hj]) (hr a) (j:=j),ad_apply,Matrix.smul_mul,
    Matrix.mul_smul,← smul_sub,← ad_apply]
  unfold prefixPad
  rw [← pad_ad (by omega),padL_loc (by omega) 0 _ j (by simp [hj])]

end Kpz.Yangian.Range

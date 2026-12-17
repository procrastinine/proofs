import Kpz.ModeExclusion.PulseInsert
import Kpz.ModeExclusion.ScalarGradient

/-!
# Projecting the two scalar cuts and the marked row
-/
noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid
open Kpz.LaxFamily Kpz.Lax Kpz.Profile.Cut.Contact
open scoped Kronecker

namespace Kpz.ModeExclusion.Quantum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a b s t : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} {R : RectangleModule ι d a s}
  {W : RectangleModule κ d b t} {D : Mat (ι × κ)} {v : ℝ}

open RectangleModule Kpz.Setting Kpz.Fibre Kpz.Profile.Cut
open scoped InnerProductSpace

open Kpz.Rows.Finite Kpz.Yangian.Periodic

variable {E : Mat (ι × κ)} {L k : ℕ}
open Kpz.ModeExclusion.Microscopic Kpz.ThermalState
variable (G : Gate ι d) (H : Gate κ d)

open Kpz.Profile.Optical Kpz.Profile.Cut.Innovation

lemma aligned_cut (D : Mat ι) (z : ℤ) (L : ℕ) :
    toMat z L (G.bn D (z+L-1)) = G.Tb D 1 := by
  have he := toMat_Sh (1-(L:ℤ)) (z+L-1) L (G.bn D 0)
  rw [show 1-(L:ℤ)+(z+L-1) = z by omega,←cutMat,cutMat_bn_any] at he
  rw [bn_translate,he,Gate.Tb,map_one,Matrix.mul_one]

lemma project_left {x : Hs d} {z : ℤ} (hk : k ≤ L) (hx : x ∈ HL (Set.Iic (z+k-1))) :
    EL (Iv z L) x = EL (Iv z k) x := by
  have he : Iv z L ∩ Set.Iic (z+k-1) = Iv z k := by
    ext i
    simp only [Set.mem_inter_iff,Set.mem_Iic,Iv,Set.mem_ofPred_eq]
    omega
  calc
    _ = EL (Iv z L) (EL (Set.Iic (z+k-1)) x) := by rw [EL_of_mem hx]
    _ = _ := by rw [EL_EL_inter,he]

lemma projected_prefix (D : Mat ι) (z : ℤ) (hk : k ≤ L) :
    EL (Iv z L) (G.bn D (z+k-1)) =
      emb z L (ptrA ((G.Uk k)ᴴ * auxHom ι _ D * G.Uk k)) := by
  have hh : 0 + k ≤ L := by omega
  rw [project_left hk (G.bn_mem _),←emb_toMat,aligned_cut,
    prefix_trace G D hk,←Bond.padL_shift 0 z,zero_add,emb_padL hh]
  simp

lemma input_cut (D : Mat ι) (z : ℤ) (j : Fin L) :
    readout G j z (joint d D) = EL (Iv z L) (G.bn D (z+j-1)) := by
  rw [projected_prefix G D z j.isLt.le]
  dsimp only [readout,LinearMap.coe_mk,AddHom.coe_mk,joint]
  rw [thA_aux]

lemma output_cut (D : Mat ι) (z : ℤ) (j : Fin L) :
    readout G j z (G.Rᴴ * joint d D * G.R) = EL (Iv z L) (G.bn D (z+j)) := by
  have h := projected_prefix G D z (show j.val+1 ≤ L from j.isLt)
  rw [Nat.cast_add,Nat.cast_one,←add_assoc,add_sub_cancel_right] at h
  rw [h]
  dsimp only [readout,LinearMap.coe_mk,AddHom.coe_mk,joint]
  rw [map_mul,map_mul,thA_aux,thA_conjTranspose,G.Uk_succ j.isLt,Gate.Rg,
    Fin.eta,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma readout_centered (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
    (ha₁ : 1 ≤ a) (ha : a < d) (z : ℤ) (j : Fin L) :
    let c := (((a:ℝ)*s/d - (s - (a:ℝ))/2:ℝ):ℂ)
    let G := R.realGate S hS ha.le ha₁ 0
    readout G j z (flatten R.centered) =
      (2:ℂ) • EL (Iv z L) (numerator hS R ha₁ ha 0 (z+j)) +
        c • emb z L (1 : Obs d L) := by
  intro c G
  have e (k : Fin n) :
      readout G j z ((R.aux S hS ha.le).T k ⊗ₖ S.V.T k) =
      EL (Iv z L) (fresh (S.V.T k) (z+j) (past hS R ha₁ ha (S.V.T k) 0 (z+j))) := by
    rw [R.aux_T]
    exact readout_pair z (Innovation.charge R S hS ha₁ ha (S.V.herm k) (S.V.trace_T k) 0) _ _
  have e' := sum_congr (s₁:=univ) rfl (fun k _ => e k)
  rw [←map_sum,←map_sum] at e'
  rw [← R.zof S hS ha.le,Zof,map_add,map_smul,map_smul,readout_one,e',Complex.ofReal_ofNat]
  rfl

end Kpz.ModeExclusion.Quantum

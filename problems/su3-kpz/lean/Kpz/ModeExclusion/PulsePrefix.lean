import Kpz.ModeExclusion.PulseFrame
import Kpz.YangianEnergy.Transfer

/-!
# Two register orders on a prefix of a longer chain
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

section
omit [Nonempty ι] [Nonempty κ] [NeZero d]

lemma front_past (H : Gate κ d) (j : Fin L) (X : Mat (ι × Fin d)) (hk : k ≤ j.val) :
    Commute (eA2 κ (thA j X)) (eB2 ι (H.Uk k)) := by
  induction k with
  | zero => rw [Gate.Uk,map_one]; exact Commute.one_right _
  | succ k ih =>
    rw [Gate.Uk_succ _ (show k < L by omega),map_mul]
    exact (commute_eA2_eB2 (Fin.ne_of_val_ne (by simp;omega)) _ _).mul_right
      (ih (by omega))

lemma back_past (G : Gate ι d) (j : Fin L) (Y : Mat (κ × Fin d)) (hk : k ≤ j.val) :
    Commute (eA2 κ (G.Uk k)) (eB2 ι (thA j Y)) := by
  induction k with
  | zero => rw [Gate.Uk,map_one]; exact Commute.one_left _
  | succ k ih =>
    rw [Gate.Uk_succ _ (show k < L by omega),map_mul]
    exact (commute_eA2_eB2 (Fin.ne_of_val_ne (by simp;omega)) _ _).mul_left
      (ih (by omega))

lemma directed_prefix (G : Gate ι d) (H : Gate κ d) (h : k ≤ L) :
    (directed G H).Uk (r := L) k = eA2 κ (G.Uk k) * eB2 ι (H.Uk k) := by
  induction k with
  | zero => rw [Gate.Uk,Gate.Uk,Gate.Uk,map_one,map_one,Matrix.mul_one]
  | succ k ih =>
    let j : Fin L := ⟨k,h⟩
    have hc := back_past G j H.R le_rfl
    rw [Gate.Uk_succ _ h,Gate.Uk_succ _ h,Gate.Uk_succ _ h,ih (by omega),map_mul,map_mul]
    unfold Gate.Rg
    rw [directed_gate,map_mul,←eA2_thA,←eB2_thA,Matrix.mul_assoc,
      ←Matrix.mul_assoc (eB2 ι _),←hc.eq]
    simp only [Matrix.mul_assoc,j]

lemma switch_prefix (G : Gate ι d) (H : Gate κ d) (h : k ≤ L)
    (he : joint d E * (eA1 κ d G.R * eB1 ι d H.R) =
      (eB1 ι d H.R * eA1 κ d G.R) * joint d E) :
    auxHom (ι × κ) (Cfg d L) E * (directed G H).Uk k =
      (eB2 ι (H.Uk k) * eA2 κ (G.Uk k)) * auxHom (ι × κ) (Cfg d L) E := by
  induction k with
  | zero => rw [Gate.Uk,Gate.Uk,Gate.Uk,map_one,map_one,Matrix.mul_one,Matrix.mul_one,Matrix.one_mul]
  | succ k ih =>
    let j : Fin L := ⟨k,h⟩
    have hc := front_past H j G.R le_rfl
    have hi := congrArg (thA j) he
    unfold joint at hi
    rw [map_mul,map_mul,map_mul,map_mul,thA_aux,←eA2_thA,←eB2_thA] at hi
    rw [Gate.Uk_succ _ h,Gate.Uk_succ _ h,Gate.Uk_succ _ h,map_mul,map_mul]
    unfold Gate.Rg
    rw [directed_gate,map_mul,←eA2_thA,←eB2_thA,←Matrix.mul_assoc,hi,Matrix.mul_assoc,ih (by omega),
      Matrix.mul_assoc,Matrix.mul_assoc,←Matrix.mul_assoc (eA2 κ (thA _ _)),hc.eq]
    simp only [Matrix.mul_assoc,j]

end

end Kpz.ModeExclusion.Quantum

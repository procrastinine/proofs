import Kpz.ModeExclusion.PulsePrefix
import Kpz.ModeExclusion.Readout
import Kpz.Profile.WaveLagCross

/-!
# Partial traces of a scalar insertion before and after a row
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

omit [NeZero d] in
lemma trace_spectator (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A : Mat (ι × Cfg d L)) :
    ptrA (eA2 κ A) = ptrA A := by
  have hu : ptrA (1 : Mat (κ × Cfg d L)) = (1 : Mat (Cfg d L)) := by
    simpa only [map_one] using Gate.ptrA_siteHomG (α := κ) (1 : Mat (Cfg d L))
  simpa only [map_one,Matrix.mul_one,hu] using double_trace A (1 : Mat (κ × Cfg d L))

omit [NeZero d] in
lemma trace_outer (A : Mat (ι × Cfg d L)) (U V : Mat (κ × Cfg d L)) :
    ptrA (eB2 ι U * eA2 κ A * eB2 ι V) = ptrA (U * siteHom κ _ (ptrA A) * V) := by
  apply siteHom_injective (α := ι × κ)
  rw [← ptr_VA2_VB2, ←MU.ptr_comm_ptr _ _ VB2_commutes_VA2,
    MU.ptr_mul_right _ (VA2_comm_eB2 _), MU.ptr_mul_left _ (VA2_comm_eB2 _),
    first_trace,← eB2_site (α := ι),← map_mul,← map_mul,second_trace]

omit [NeZero d] in
lemma trace_cut (Q : Mat κ) (A : Mat (ι × Cfg d L)) :
    ptrA ((eB2 ι H.Ug)ᴴ *
      (eB2 ι (auxHom κ _ Q) * eA2 κ A) * eB2 ι H.Ug) =
      H.Tb Q (ptrA A) := by
  rw [←Matrix.mul_assoc,←eB2_conjTranspose,←map_mul,trace_outer,Gate.Tb,Matrix.mul_assoc H.Ugᴴ]

omit [NeZero d] in
lemma trace_row (A : Mat (ι × Cfg d L)) :
    ptrA ((eB2 ι H.Ug)ᴴ * eA2 κ A * eB2 ι H.Ug) =
      H.TcU (ptrA A) := by
  rw [←eB2_conjTranspose,trace_outer,Gate.TcU]

omit [NeZero d] in
lemma insert_output (j : Fin L) (hj : j.val+1 = L) (X : Mat (ι × Fin d)) :
    let U := (directed G H).Uk j.val (r := L)
    let B := eB1 ι d H.R
    ptrA (Uᴴ * thA j (Bᴴ * eA1 κ d X * B) * U) =
      H.TcU (ptrA ((G.Uk j.val)ᴴ * thA j X * G.Uk j.val)) := by
  intro U B
  have hu : thA j B * U = eA2 κ (G.Uk j.val) * eB2 ι H.Ug := by
    unfold U B
    rw [←eB2_thA,directed_prefix _ _ j.isLt.le,←Matrix.mul_assoc,
      ←(back_past G j H.R le_rfl).eq,Matrix.mul_assoc,←map_mul]
    have hs : thA j H.R * H.Uk j.val = H.Ug := by
      simpa only [hj,Gate.Uk_eq_Ug,Gate.Rg,Fin.eta] using (H.Uk_succ j.isLt).symm
    rw [hs]
  rw [map_mul,map_mul,thA_conjTranspose,←eA2_thA,←trace_row H,
    map_mul,map_mul,eA2_conjTranspose]
  have hs (Y : Mat ((ι × κ) × Cfg d L)) :
      Uᴴ * ((thA j B)ᴴ * Y * thA j B) * U =
      (thA j B * U)ᴴ * Y * (thA j B * U) := by
    rw [conjTranspose_mul];simp only [Matrix.mul_assoc]
  rw [hs,hu,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [NeZero d] in
lemma insert_input (he : joint d E * (eA1 κ d G.R * eB1 ι d H.R) =
      (eB1 ι d H.R * eA1 κ d G.R) * joint d E) (hu : Eᴴ * E = 1)
    (j : Fin L) (X : Mat (ι × Fin d)) :
    let U := (directed G H).Uk j.val (r := L)
    let Z := joint d E
    ptrA (Uᴴ * thA j (Zᴴ * eA1 κ d X * Z) * U) =
      ptrA ((G.Uk j.val)ᴴ * thA j X * G.Uk j.val) := by
  intro U Z
  have e := switch_prefix G H j.isLt.le he
  let V := eB2 ι (H.Uk (r := L) j.val)
  let W := eA2 κ (G.Uk (r := L) j.val)
  let A := eA2 κ (thA j X)
  have hv : Vᴴ * A * V = A := by
    have hc : Commute A V := front_past H j X le_rfl
    rw [Matrix.mul_assoc,hc.eq,←Matrix.mul_assoc]
    unfold V
    rw [←eB2_conjTranspose,←map_mul,(H.Uk_unitary _).1,map_one,Matrix.one_mul]
  let T := auxHom (ι × κ) (Cfg d L) E
  have hs : Uᴴ * (Tᴴ * A * T) * U = Tᴴ * (Wᴴ * A * W) * T := by
    have h₁ : Uᴴ * (Tᴴ * A * T) * U = (T*U)ᴴ * A * (T*U) := by
      rw [conjTranspose_mul];simp only [Matrix.mul_assoc]
    rw [h₁,show T*U = V*W*T from e,conjTranspose_mul,conjTranspose_mul]
    calc
      _ = Tᴴ * (Wᴴ * (Vᴴ*A*V) * W) * T := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hv]
  unfold Z joint
  rw [map_mul,map_mul,thA_conjTranspose,thA_aux,←eA2_thA,hs,ptrA_conjugate hu]
  unfold W A
  rw [←eA2_conjTranspose,←map_mul,←map_mul,trace_spectator]

end Kpz.ModeExclusion.Quantum

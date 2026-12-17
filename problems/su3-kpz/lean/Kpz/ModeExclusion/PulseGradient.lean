import Kpz.ModeExclusion.PulseReadout

/-!
# The scalar pulse moves by a difference of two mixed cuts

This is an identity of physical Hilbert space vectors for any two
allowed rectangles. It does not use a continuum process or a volume
limit in time.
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

open Kpz.Profile.Optical

lemma readout_input (he : joint d E * (eA1 κ d G.R * eB1 ι d H.R) =
      (eB1 ι d H.R * eA1 κ d G.R) * joint d E) (hu : Eᴴ * E = 1)
    (j : Fin L) (z : ℤ) (X : Mat (ι × Fin d)) :
    readout (directed G H) j z ((joint d E)ᴴ * eA1 κ d X * joint d E) =
      readout G j z X :=
  congrArg (emb z L) (insert_input G H he hu j X)

lemma readout_output (j : Fin L) (hj : j.val+1 = L) (z : ℤ) (X : Mat (ι × Fin d)) :
    let B := eB1 ι d H.R
    readout (directed G H) j z (Bᴴ * eA1 κ d X * B) =
      emb z L (H.TcU (toMat z L (readout G j z X))) := by
  intro B
  dsimp only [readout,LinearMap.coe_mk,AddHom.coe_mk]
  rw [toMat_emb]
  exact congrArg (emb z L) (insert_output G H j hj X)

variable {E : Mat (ι × κ)} (hu : Eᴴ * E = 1)
    (h : Tangent (frontAxis κ R) (backAxis ι W) v (joint d E) (joint d D))
    (hS : IsDefiningSU S) (ha : a < d) (ha₁ : 1 ≤ a) (hb : b ≤ d) (hb₁ : 1 ≤ b)

include h hu in
lemma Tangent.prefix (j : Fin L) (hj : j.val+1 = L) (z : ℤ) :
    let P := pairedRow hS R W ha.le ha₁ hb hb₁ v
    let H := W.realGate S hS hb hb₁ v
    let x := numerator hS R ha₁ ha 0 (z+j)
    (halfWidth a s:ℂ)^2 •
      EL (Iv z L) (P.bn D (z+j-1) - P.bn D (z+j)) =
      (2:ℂ) • (emb z L (H.TcU (toMat z L x)) - EL (Iv z L) x) := by
  intro P H x
  let G := R.realGate S hS ha.le ha₁ 0
  obtain ⟨e,f⟩ := h.frame hS ha.le ha₁ hb hb₁
  have g := congrArg (readout (directed G H) j z) f
  change _ = readout (directed G H) j z _ at g
  rw [map_smul,map_sub,map_sub,input_cut,output_cut,readout_output G H j hj,
    readout_input G H e hu, readout_centered hS R ha₁ ha] at g
  rw [toMat_add,toMat_smul,toMat_EL,toMat_smul,toMat_emb,H.TcU_add,H.TcU_smul,
    H.TcU_smul,H.TcU_one,emb_add,emb_smul,emb_smul,add_sub_add_right_eq_sub,←smul_sub] at g
  rw [map_sub]
  exact g

include h hu in
theorem Tangent.gradient (x : ℤ) :
    let P := pairedRow hS R W ha.le ha₁ hb hb₁ v
    let H := W.realGate S hS hb hb₁ v
    let y := increment hS R ha₁ ha 0 x
    P.bn D (x-1) - P.bn D x = (2:ℂ) • (H.Trow y - y) := by
  intro P H y
  have hy : y ∈ HL (Set.Iic x) := (last_increment hS R ha₁ ha 0 x).past
  have he : x-1+1 = x := by omega
  have hl := Submodule.sub_mem (HL (Set.Iic x))
    (HL_mono (Set.Iic_subset_Iic.mpr (show x-1 ≤ x by omega)) (P.bn_mem (Q:=D) _))
    (P.bn_mem (Q:=D) _)
  have hr := Submodule.smul_mem (HL (Set.Iic x)) (2:ℂ)
    (Submodule.sub_mem _ (H.Trow_mem_Iic hy) hy)
  apply ext_past (x := x-1) (by rw [he];exact hl) (by rw [he];exact hr)
  intro j
  let z := x-1-j
  have hz : z+((j+2:ℕ):ℤ)-1 = x := by unfold z;omega
  have hk : z+((j+1:ℕ):ℤ) = x := by unfold z;omega
  have h₀ : (halfWidth a s:ℂ)^2 ≠ 0 := by
    have ht := RectangleModule.positive_denom ha₁ 0 s
    rw [zero_pow (by decide),zero_add] at ht
    exact_mod_cast ht.ne'
  have f := Tangent.prefix hu h hS ha ha₁ hb hb₁ (⟨j+1,Nat.lt_succ_self _⟩ : Fin (j+2)) rfl z
  dsimp only [Fin.val_mk] at f
  rw [hk] at f
  change EL (Iv z (j+2)) _ = EL (Iv z (j+2)) _
  have hy' : y ∈ HL (Set.Iic (z+((j+2:ℕ):ℤ)-1)) := by rw [hz];exact hy
  rw [map_smul,map_sub _ (H.Trow y),H.EL_Trow hy']
  unfold y increment rowDenom
  rw [toMat_smul,H.TcU_smul,emb_smul,map_smul,←smul_sub,smul_comm (2:ℂ),
    zero_pow (by decide),zero_add,Complex.ofReal_pow,←f,inv_smul_smul₀ h₀]

end Kpz.ModeExclusion.Quantum

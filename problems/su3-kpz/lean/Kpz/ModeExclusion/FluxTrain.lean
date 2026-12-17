import Kpz.ModeExclusion.EnergyFlow

/-! # The three-site train equation for the exchange energy current -/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical
open Kpz.Profile.Cut.Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
open Kpz.Rows.Finite Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
variable {L j : ℕ} (b : ℤ)
open scoped Kronecker

open Kpz.Singlet (adB adB_eq_Kb adB_eq_zero Kfun_eq_sum_adB)

namespace Train

variable {κ : Type} [Fintype κ] [DecidableEq κ]
abbrev Op (κ : Type) := Matrix κ κ ℂ

def act (P A : Op κ) := Complex.I • (P*A-A*P)

variable (P Q A B C : Op κ)

lemma act_product : act P (A * B) = act P A * B + A * act P B := by
  unfold act
  rw [smul_mul_assoc,mul_smul_comm,←smul_add]
  congr 1
  noncomm_ring

omit [DecidableEq κ] in
lemma act_sub : act P (A-B) = act P A - act P B := by
  unfold act
  rw [Matrix.mul_sub,Matrix.sub_mul]
  module

lemma act_smul (w : ℂ) : act P (w • A) = w • act P A := by
  unfold act
  rw [mul_smul_comm,smul_mul_assoc,←smul_sub,smul_comm]

omit [DecidableEq κ] in
lemma act_commute (hc : Commute P A) : act P A = 0 := by
  rw [act,hc.eq,sub_self,smul_zero]

lemma act_jacobi : act (act P Q) A = act P (act Q A) - act Q (act P A) := by
  unfold act
  simp only [smul_mul_assoc,mul_smul_comm,←smul_sub]
  congr 2
  noncomm_ring

/-- Adjacent derivatives cancel, leaving two translated copies of the same insertion. -/
theorem local_flux (w : ℂ)
    (hc : Commute P C) (ha : Commute Q A)
    (hp : act P (B*A) = w • (A-B)) (hq : act Q (C*B) = w • (B-C))
    (hs : Commute Q (B+C)) :
    act (act P Q) (C*(B*A)) = w • ((act Q B + w • 1)*A-C*(act P A+w • 1)) := by
  have h₁ : act Q (C*(B*A)) = w • ((B-C)*A) := by
    rw [←Matrix.mul_assoc,act_product,hq,act_commute _ _ ha,Matrix.mul_zero,
      add_zero,smul_mul_assoc]
  have h₂ : act P (C*(B*A)) = w • (C*(A-B)) := by
    rw [act_product,act_commute _ _ hc,Matrix.zero_mul,zero_add,hp,mul_smul_comm]
  have hu : act Q C = -act Q B := by
    have hh := hs.eq
    rw [Matrix.mul_add,Matrix.add_mul] at hh
    unfold act
    rw [←smul_neg]
    congr 1
    rw [neg_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (Q*C)];exact hh)
  rw [act_jacobi,h₁,h₂,act_smul,act_smul,←smul_sub,Matrix.sub_mul,Matrix.mul_sub,
    act_sub,act_sub,hp,act_product,act_commute _ _ hc,Matrix.zero_mul,zero_add,
    act_product _ C A,act_commute _ _ ha,Matrix.mul_zero,add_zero,hq,hu]
  congr 1
  rw [Matrix.add_mul,Matrix.mul_add,smul_mul_assoc,mul_smul_comm,Matrix.one_mul,
    Matrix.mul_one,Matrix.neg_mul]
  module

omit [NeZero d] [Nonempty ι] in
lemma gate_swap (G : Gate ι d) :
    Commute (emb23 (ι:=ι) (κ:=Fin d) swapM)
      (emb12 (κ':=Fin d) G.R + emb13 (κ:=Fin d) G.R) := by
  unfold Commute SemiconjBy
  ext ⟨i,x,y⟩ ⟨j,z,u⟩
  rw [swap_left_entry,swap_right_entry,Matrix.add_apply,Matrix.add_apply,
    emb12_apply,emb13_apply,emb12_apply,emb13_apply,add_comm]

open Gate

def hSite (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) [NeZero d]
    (b : ℤ) (L j : ℕ) : Joint ι d L :=
  siteHom ι _ ((swapBond d).bondF b L (b+j))

omit [Nonempty ι] in
lemma frame_swap (G : Gate ι d) (hj : j+2 ≤ L) :
    Commute (hSite ι d b L j) (G.Rg (⟨j,Nat.lt_of_succ_lt hj⟩ : Fin L) + G.Rg ⟨j+1,hj⟩) := by
  have h := congrArg (th2 (α:=ι) (⟨j,Nat.lt_of_succ_lt hj⟩ : Fin L) ⟨j+1,hj⟩ (by simp))
    (gate_swap G).eq
  simp only [map_mul,map_add,th2_emb12,th2_emb13,th2_emb23 hj b] at h
  rw [hSite,bondF_eq_padL _ _ hj,swapBond_h,toCfg_swapM] at *
  exact h

lemma frame_two (hP : S.h = swapM) (u : ℝ) (hj : j+2 ≤ L) :
    let G := R.realGate S hS ha.le ha₁ u
    act (hSite ι d b L j) (G.Rg (⟨j+1,hj⟩ : Fin L) * G.Rg ⟨j,by omega⟩) =
      readScale a s u • (G.Rg (⟨j,Nat.lt_of_succ_lt hj⟩ : Fin L) - G.Rg ⟨j+1,hj⟩) := by
  exact two_gate_frame hS R ha₁ ha b hP u hj

end Train
end Kpz.ModeExclusion.Microscopic

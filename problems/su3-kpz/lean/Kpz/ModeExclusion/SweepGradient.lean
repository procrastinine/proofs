import Kpz.ModeExclusion.Readout

/-! # Bond-energy gradient from the two-gate equation -/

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


private lemma tangent {κ : Type} [Fintype κ] [DecidableEq κ] (A B V M : Matrix κ κ ℂ) (c : ℂ)
    (ha : Aᴴ*A = 1) (hb : Bᴴ*B = 1) (hv : Vᴴ*V = 1) (hc : M*V = V*M)
    (h : Complex.I • (M*(B*A)-B*A*M) = c • (A-B)) :
    Complex.I • ((B*(A*V))ᴴ*M*(B*(A*V)) - M) =
      c • ((A*V)ᴴ*Bᴴ*(A*V) - Vᴴ*Aᴴ*V) := by
  let W := B*(A*V)
  have hu : Wᴴ*W = 1 := by
    unfold W
    rw [conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc _ Bᴴ,hb,Matrix.mul_one,
      conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc _ Aᴴ,ha,Matrix.mul_one,hv]
  have he : Complex.I • (M*W-W*M) = c • (A*V-B*V) := by
    have e := congrArg (fun X => X*V) h
    rw [smul_mul_assoc,Matrix.sub_mul,smul_mul_assoc,Matrix.sub_mul] at e
    simp only [Matrix.mul_assoc] at e
    rw [hc] at e
    simpa only [W,Matrix.mul_assoc] using e
  have hd := congrArg (fun X => Wᴴ * X) he
  rw [mul_smul_comm,Matrix.mul_sub,←Matrix.mul_assoc,←Matrix.mul_assoc Wᴴ W,hu,Matrix.one_mul,
    mul_smul_comm,Matrix.mul_sub] at hd
  have h₁ : Wᴴ * (A * V) = (A * V)ᴴ * Bᴴ * (A * V) := by unfold W;rw [conjTranspose_mul]
  have h₂ : Wᴴ * (B * V) = Vᴴ * Aᴴ * V := by
    unfold W
    rw [conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc _ Bᴴ,hb,Matrix.mul_one,
      conjTranspose_mul]
  rw [h₁,h₂] at hd
  exact hd

lemma two_gate_frame (hP : S.h = swapM) (u : ℝ) (hj : j+2 ≤ L) :
    let G := R.realGate S hS ha.le ha₁ u
    let H := siteHom ι _ ((swapBond d).bondF b L (b+j))
    let A := G.Rg (⟨j,Nat.lt_of_succ_lt hj⟩ : Fin L)
    let B := G.Rg (⟨j+1,hj⟩ : Fin L)
    Complex.I • (H*(B*A)-B*A*H) = readScale a s u • (A-B) := by
  intro G H A B
  let F := fixedData R hS ha.le
  have h := fixedData_sutherland R hS hP ha.le 1 le_rfl u
  have hr : G.R = readScale a s u • F.L 1 u := rfl
  have hw : readScale a s u = (((Real.sqrt (rowDenom a s u))⁻¹:ℝ):ℂ) :=
    (Complex.ofReal_inv _).symm
  rw [hw]
  refine G.suth_frame (swapBond d) (h:=S.h) (by rw [hP,swapBond_h,toCfg_swapM]) ?_ b hj
  rw [←hw,hr,emb12_smul',emb13_smul',smul_mul_assoc,mul_smul_comm,mul_smul_comm,mul_smul_comm,
    smul_mul_assoc,smul_mul_assoc,←smul_sub,←smul_sub,smul_comm Complex.I,smul_comm Complex.I,h,
    ←smul_sub]

lemma projected_change (G : Gate ι d) (X : Obs d (j+2)) (c : ℂ)
    (hc : Commute (siteHom ι _ X) (G.Uk j))
    (he : let X' := siteHom ι _ X
          let A := G.Rg (⟨j,Nat.lt_succ_of_lt (Nat.lt_succ_self j)⟩ : Fin (j+2))
          let B := G.Rg (⟨j+1,Nat.lt_succ_self _⟩ : Fin (j+2))
          Complex.I • (X'*(B*A)-B*A*X') = c • (A-B)) :
    Complex.I • emb b (j+2) (G.TcU X - X) =
      c • (readout G (⟨j+1,Nat.lt_succ_self _⟩ : Fin (j+2)) b G.Rᴴ -
        readout G (⟨j,Nat.lt_succ_of_lt (Nat.lt_succ_self j)⟩ : Fin (j+2)) b G.Rᴴ) := by
  let A := G.Rg (⟨j,Nat.lt_succ_of_lt (Nat.lt_succ_self j)⟩ : Fin (j+2))
  let B := G.Rg (⟨j+1,Nat.lt_succ_self _⟩ : Fin (j+2))
  have h := tangent A B (G.Uk j) (siteHom ι _ X) c (G.Rg_unitary _).1 (G.Rg_unitary _).1
    (G.Uk_unitary j).1 hc.eq he
  have h' := congrArg (fun Y => emb b (j+2) (ptrA Y)) h
  rw [Rows.ptrA_smul,ptrA_sub',Gate.ptrA_siteHomG,emb_smul,Rows.ptrA_smul,ptrA_sub',
    emb_smul,emb_sub _ (ptrA _) (ptrA _)] at h'
  dsimp only [readout,LinearMap.coe_mk,AddHom.coe_mk,Fin.val_mk]
  rw [Gate.TcU,←Gate.Uk_eq_Ug,G.Uk_succ (show j+1 < j+2 from Nat.lt_succ_self _),
    G.Uk_succ (show j < j+2 from Nat.lt_succ_of_lt (Nat.lt_succ_self _)),thA_conjTranspose,thA_conjTranspose]
  exact h'

theorem bond_change (hP : S.h = swapM) (u : ℝ) (j : ℕ) :
    let G := R.realGate S hS ha.le ha₁ u
    let X := (swapBond d).bondF b (j+2) (b+j)
    Complex.I • emb b (j+2) (G.TcU X-X) =
      readScale a s u • (readout G (⟨j+1,Nat.lt_succ_self _⟩ : Fin (j+2)) b G.Rᴴ -
        readout G (⟨j,Nat.lt_succ_of_lt (Nat.lt_succ_self j)⟩ : Fin (j+2)) b G.Rᴴ) := by
  intro G X
  refine projected_change b G X _ (G.commute_Uk j
    (fun i hi => G.comm_bond_Rg (swapBond d) b j i (by omega) (by omega))).1 ?_
  exact two_gate_frame hS R ha₁ ha b hP u le_rfl

end Kpz.ModeExclusion.Microscopic

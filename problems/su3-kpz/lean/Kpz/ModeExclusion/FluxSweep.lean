import Kpz.ModeExclusion.FluxTrain
import Kpz.ThermalTransport.LocalSeed

/-! # Energy-current insertions telescope along an arbitrary finite sweep -/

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

section Algebra

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {P Q A B C V : Op κ} {w : ℂ}

omit [DecidableEq κ] in
lemma commute_act (hp : Commute P V) (hq : Commute Q V) : Commute (act P Q) V :=
  ((hp.mul_left hq).sub_left (hq.mul_left hp)).smul_left _

lemma pushed (h : act (act P Q) (C*(B*A)) = w • ((act Q B + w • 1)*A-C*(act P A+w • 1)))
    (hp : Commute P V) (hq : Commute Q V) (hc : Cᴴ*C = 1)
    (hu : (C*(B*(A*V)))ᴴ * (C*(B*(A*V))) = 1) :
    let J := act P Q
    let X := C*(B*(A*V))
    Complex.I • (Xᴴ * J * X - J) = w •
      (Xᴴ * (act Q B + w • 1) * (A*V) - (B*(A*V))ᴴ * (act P A + w • 1) * V) := by
  intro J X
  have e : act J X = w • ((act Q B + w • 1)*(A*V) - C*((act P A+w • 1)*V)) := by
    unfold X J
    rw [←Matrix.mul_assoc B,←Matrix.mul_assoc C,act_product,h,act_commute _ _ (commute_act hp hq),
      Matrix.mul_zero,add_zero,smul_mul_assoc,Matrix.sub_mul,Matrix.mul_assoc _ A,
      Matrix.mul_assoc C]
  have e' := congrArg (fun z => Xᴴ*z) e
  have he : Xᴴ*C = (B*(A*V))ᴴ := by
    unfold X
    rw [conjTranspose_mul,Matrix.mul_assoc,hc,Matrix.mul_one]
  change Xᴴ * X = 1 at hu
  rw [act,mul_smul_comm,Matrix.mul_sub,←Matrix.mul_assoc,←Matrix.mul_assoc _ X,hu,
    Matrix.one_mul,mul_smul_comm,Matrix.mul_sub,←Matrix.mul_assoc Xᴴ C,he,
    ←Matrix.mul_assoc Xᴴ (act Q B+w • 1),←Matrix.mul_assoc (B*(A*V))ᴴ (act P A + w • 1) V] at e'
  exact e'

end Algebra

def flux (d : ℕ) [NeZero d] (b : ℤ) (L j : ℕ) : Obs d L :=
  act ((swapBond d).bondF b L (b+j)) ((swapBond d).bondF b L (b+(j+1:ℕ)))

lemma flux_before (j : ℕ) : Before (j+3) (flux d b L j) := by
  intro i hi r s
  have h₁ := (swapBond d).comm_bondF b (b+j) i (by omega) (by omega) r s
  have h₂ := (swapBond d).comm_bondF b (b+(j+1:ℕ)) i (by omega) (by omega) r s
  exact commute_act h₁ h₂

def potential (G : Gate ι d) (w : ℂ) (hj : j+2 ≤ L) : Joint ι d L :=
  (G.Uk (j+2))ᴴ * (act (hSite ι d b L j) (G.Rg ⟨j,Nat.lt_of_succ_lt hj⟩) + w • 1) * G.Uk j

lemma potential_step (hP : S.h = swapM) (u : ℝ) (hj : j+3 ≤ L) :
    let G := R.realGate S hS ha.le ha₁ u
    let w := readScale a s u
    let Z := siteHom ι _ (flux d b L j)
    Complex.I • (G.Ugᴴ * Z * G.Ug - Z) =
      w • (potential b G w (j:=j+1) hj - potential b G w (j:=j) (by omega : j+2 ≤ L)) := by
  intro G w Z
  let A := G.Rg (⟨j,by omega⟩ : Fin L)
  let B := G.Rg (⟨j+1,by omega⟩ : Fin L)
  let C := G.Rg (⟨j+2,by omega⟩ : Fin L)
  let P := hSite ι d b L j
  let Q := hSite ι d b L (j+1)
  have he : Z = act P Q := by
    dsimp only [Z,flux,act,hSite,P,Q]
    rw [map_smul,map_sub,map_mul,map_mul]
  have h₁ : Commute P C := (G.comm_bond_Rg (swapBond d) b j (⟨j+2,hj⟩ : Fin L) (by dsimp;omega) (by dsimp;omega)).1
  have h₂ : Commute Q A := (G.comm_bond_Rg (swapBond d) b (j+1) (⟨j,by omega⟩ : Fin L) (by dsimp;omega) (by dsimp;omega)).1
  have h := local_flux P Q A B C w h₁ h₂
    (frame_two hS R ha₁ ha b hP u (by omega))
    (frame_two hS R ha₁ ha b hP u hj) (frame_swap b G hj)
  have hf (m : ℕ) (hm : j ≤ m) : Commute (hSite ι d b L m) (G.Uk j) :=
    (G.commute_Uk j fun i hi => G.comm_bond_Rg (swapBond d) b m i (by omega) (by omega)).1
  have hU := (G.Uk_unitary (r:=L) (j+3)).1
  rw [G.Uk_succ hj,G.Uk_succ (by omega : j+1 < L),G.Uk_succ (by omega : j < L)] at hU
  have hx : (G.Uk (j+3))ᴴ * Z * G.Uk (j+3) = G.Ugᴴ * Z * G.Ug :=
    clip_right G (flux_before b j) hj
  rw [←hx,he,potential,potential,G.Uk_succ hj,G.Uk_succ (by omega : j+1 < L),
    G.Uk_succ (by omega : j < L)]
  exact pushed h (hf j le_rfl) (hf _ (by omega)) (G.Rg_unitary _).1 hU

end Train
end Kpz.ModeExclusion.Microscopic

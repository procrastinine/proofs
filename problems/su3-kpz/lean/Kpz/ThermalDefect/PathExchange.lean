import Kpz.ThermalDefect.PathPreservation
import Kpz.ThermalState.FusionExchange
import Kpz.Yangian.BlockRestriction
import Kpz.ThermalRegister.Crossing

/-!
# Exchange on a physical rectangle

Only the classical spin embedding and the Young path are required
on the physical slots. Their intrinsic level-one charge cancels
on the full image of the embedding.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState.Fusion Kpz.Profile Kpz.Profile.Scatter
open scoped Kronecker ComplexConjugate Topology

namespace Kpz.ThermalDefect.Slots

variable {d k a s b m n : ℕ}
  {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] {P : Placement k d b m}

open Kpz.ThermalRegister
variable {N : ℕ} {G : LieAlg N} {F : Rep G (Fin k)}
  {A : Rep G ι} {V : Rep G (Fin d)} {R : RectangleModule ι k a s}

def Placement.Carries (P : Placement k d b m) (F : Rep G (Fin k)) (V : Rep G (Fin d)) :=
  ∀ x, (∑ p : Fin (b*m), loc p (F.T x)) * P.j = P.j * V.T x

lemma Placement.Carries.lift (hf : P.Carries F V) (ι : Type) [Fintype ι] [DecidableEq ι]
    (x : Fin N) :
    spinOn (spinSlot ι F) univ x * ((1:Mat ι) ⊗ₖ P.j) =
       ((1:Mat ι) ⊗ₖ P.j) * siteR V x := by
  simp only [spinOn,spinSlot,← map_sum]
  simp only [siteHom_apply,siteR,← mul_kronecker_mul,
    Matrix.one_mul,hf x]

lemma Placement.IsPath.zero (h : P.IsPath) (hf : CasimirShift F F swapM)
    (ι : Type) [Fintype ι] [DecidableEq ι] (x : Fin N) :
    levelOneOn G (spinSlot ι F) (intrinsic (spinSlot ι F)) univ x *
       ((1:Mat ι) ⊗ₖ P.j) = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro y
  rw [Matrix.zero_mulVec,← mulVec_mulVec]
  apply PathSpace.cancellation _ slotPerm_herm (defining_pairs ι _ hf)
  apply (h.project _).mp
  rw [mulVec_mulVec,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_assoc,
    P.left,Matrix.mul_one]

def Placement.gate (P : Placement k d b m) (R : RectangleModule ι k a s) (z : ℂ) :=
  physicalBlock P.p P.j (orderedSlots (slotGate (b:=b) (m:=m) R z))

theorem Placement.IsPath.exchange (h : P.IsPath) (hf : CasimirShift F F swapM)
    (hv : P.Carries F V) (ha : a ≤ k) (hr : CasimirShift A F (flatten R.centered)) (z : ℂ) :
    Intertwines A V z (P.gate R z) := by
  let J := (1:Mat ι) ⊗ₖ P.j
  let L := (1:Mat ι) ⊗ₖ P.p
  have left : L * J = 1 := by
    simp only [J,L,← mul_kronecker_mul,P.left,Matrix.one_mul,Matrix.one_kronecker_one]
  have aux (x) : siteL A x * J = J * siteL A x := by
    simp only [siteL,J,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have he : BlockExchange G (siteL A) (fun x => z • siteL A x)
      (siteR V) (fun _ => 0) (P.gate R z) := by
    refine (slots_exchange hr ha z).descend left (h.restricts R z) aux ?_
      (hv.lift ι) ?_
    · intro x
      rw [Matrix.smul_mul,Matrix.mul_smul,aux]
    · intro x
      rw [h.zero hf,Matrix.mul_zero]
  exact ⟨he.spin,fun x => by simpa only [add_zero] using he.order x⟩

end Kpz.ThermalDefect.Slots

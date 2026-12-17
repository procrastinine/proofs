import Kpz.ThermalRegister.RootCoordinates
import Kpz.ThermalCurrent.VertexRootTransfer

/-!
# Transport of a normalized root basis

The compact coordinates of a faithful realization determine the
Cartan and root generators in any other representation. Transport of
the split Casimir uses the identity resolution in adjoint coordinates.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}
variable {L J : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
  {ρ ω η : L → ℝ} {x : Fin N → ℝ} {s : ℝ} {X : Matrix (Fin n) Unit ℂ}
open Kpz.ThermalCurrent.Reduction

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {T : Fin N → Matrix ι ι ℂ} {P : Matrix ι ι ℂ}

open Kpz.ThermalCurrent.Extreme

variable {m : ℕ} {W : Rep G (Fin m)}

lemma send_bracket (W : Rep G (Fin m)) (hV : V.cT ≠ 0) {Y Z : One n}
    (hy : Y ∈ lieImage V) (hz : Z ∈ lieImage V) :
    adM (send V W Y) (send V W Z) = send V W (adM Y Z) := by
  obtain ⟨v,rfl⟩ := hy
  obtain ⟨w,rfl⟩ := hz
  rw [send_lc hV,send_lc hV,V.lc_apply v,W.lc_apply v,
    ad_sum_left,ad_sum_left,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [ad_smul_left,ad_smul_left,map_smul,ad_apply,ad_apply,V.comm_lc,W.comm_lc,
    send_lc hV]

def pairTensor (W : Rep G (Fin m)) : One N →ₗ[ℂ] Two m where
  toFun M := ∑ a, ∑ b, M a b • (W.T a ⊗ₖ W.T b)
  map_add' M M' := by simp only [Matrix.add_apply,add_smul,sum_add_distrib]
  map_smul' c M := by simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,
    Finset.smul_sum,smul_smul]

lemma pairTensor_one (W : Rep G (Fin m)) : pairTensor W 1 = coupling W := by
  simp only [pairTensor,LinearMap.coe_mk,AddHom.coe_mk,Matrix.one_apply,
    ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,ite_true,coupling]

lemma pairTensor_outer (W : Rep G (Fin m)) (u v : Fin N → ℂ) :
    pairTensor W (vecMulVec u v) = W.lc u ⊗ₖ W.lc v := by
  rw [W.lc_apply,W.lc_apply,sum_kron]
  simp only [pairTensor,LinearMap.coe_mk,AddHom.coe_mk,vecMulVec_apply,
    kron_sum,smul_kronecker,kronecker_smul,Finset.smul_sum,smul_smul]

lemma send_dual_basis (W : Rep G (Fin m)) (R : RootBasis V L J) (hV : V.cT ≠ 0) :
    coupling W = (∑ a, cartan R W a ⊗ₖ cartan R W a) +
      ∑ j, (raiseOp R W j ⊗ₖ (raiseOp R W j)ᴴ +
        (raiseOp R W j)ᴴ ⊗ₖ raiseOp R W j) := by
  have h (j : J) : W.lc (fVec R j) = (raiseOp R W j)ᴴ := send_star hV (R.root j)
  rw [← pairTensor_one,coords_identity R hV]
  simp only [map_add,map_sum,pairTensor_outer,h]
  rfl

def onRep (R : RootBasis V L J) (hV : V.cT ≠ 0) (W : Rep G (Fin m)) :
    RootBasis W L J where
  E := raiseOp R W
  N := R.N
  anti := R.anti
  raise := by
    intro i j
    rw [raiseOp,raiseOp,send_bracket W hV (R.root _) (R.root _),R.raise,map_sum]
    simp only [map_smul,raiseOp]
  mixed := by
    intro i j hij
    rw [raiseOp,raiseOp,← send_star hV (R.root _),
      send_bracket W hV (lieImage_star (R.root _)) (R.root _),R.mixed i j hij,map_sum]
    simp only [map_add,map_smul,fun j => send_star (B:=W) hV (R.root j),raiseOp]
  H := cartan R W
  w := R.w
  cartan _ := send_mem _
  root _ := send_mem _
  herm := cartan_star hV
  abelian := by
    intro a b
    rw [cartan,cartan,send_bracket W hV (R.cartan _) (R.cartan _),R.abelian,map_zero]
  eig := by
    intro a j
    rw [cartan,raiseOp,send_bracket W hV (R.cartan _) (R.root _),R.eig,map_smul]
  nonzero := R.nonzero
  additive := R.additive
  dual_basis := send_dual_basis W R hV

theorem onRep_matches (R : RootBasis V L J) (hV : V.cT ≠ 0) (W : Rep G (Fin m)) :
    Matching (onRep R hV W) V R.H R.E :=
  ⟨fun a => ⟨hVec R a,rfl,hVec_lc hV R a⟩,
    fun j => ⟨eVec R j,rfl,eVec_lc hV R j⟩⟩

end Kpz.ThermalRegister.Casimir

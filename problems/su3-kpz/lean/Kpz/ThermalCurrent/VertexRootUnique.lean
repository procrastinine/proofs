import Kpz.ThermalCurrent.VertexRootTransfer
import Kpz.ThermalCurrent.VertexRootReflection

/-!
# Common highest roots for a choice of orientation

The same orientation of the root spaces cannot make two distinct
roots highest. This follows by applying the overlap lemma in the
adjoint representation. Neither an ordered basis of simple roots
nor a specified Weyl group element is needed.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Branching

open Kpz.ThermalRegister.Casimir

variable {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J L : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
    {ρ ω η : L → ℝ} {Γ : LongRoots I L} {a : I → J}
    {X : Matrix (Fin d) Unit ℂ} {Y : Matrix Unit (Fin d) ℂ}


open Extreme

variable {S : Kpz.LaxFamily.Setting N d} {U : RootBasis S.V L J}
    {A M : One d} {i j : J}

def column (V : Rep G (Fin d)) (M : One d) : Matrix (Fin N) Unit ℂ :=
  Matrix.of fun b _ => coords V M b

lemma send_column (ha : A ∈ lieImage S.V) (hm : M ∈ lieImage S.V) :
    send S.V (adjointRep S) A * column S.V M = column S.V (adM A M) := by
  have hh : send S.V (adjointRep S) A *ᵥ coords S.V M = coords S.V (adM A M) := by
    apply S.V.lc_injective S.cV_pos.ne'
    rw [lc_coords S.cV_pos.ne' (lieImage_ad ha hm)]
    obtain ⟨z,rfl⟩ := ha
    rw [send_lc S.cV_pos.ne',(adjointRep S).lc_apply z,S.V.lc_apply z,ad_sum_left]
    simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,map_sum,map_smul,ad_smul_left]
    refine Finset.sum_congr rfl fun a _ => ?_
    change z a • S.V.lc (adjointT S.𝔤 a *ᵥ coords S.V M) = _
    rw [adjointT_lc,lc_coords S.cV_pos.ne' hm]
  exact Matrix.ext fun a _ => congrFun hh a

lemma root_nonzero (h : RootFrame U ρ) (i : J) : column S.V (U.E i) ≠ 0 := by
  intro he
  have ht : coords S.V (U.E i) = 0 := funext fun a => congrArg (fun X => X a ()) he
  apply h.faithful i
  rw [← lc_coords S.cV_pos.ne' (U.root i),ht,map_zero]

lemma diagonal_column (U : RootBasis S.V L J) (i : J) (a : L) :
    cartan U (adjointRep S) a * column S.V (U.E i) =
      (U.w a i:ℂ) • column S.V (U.E i) := by
  rw [cartan,send_column (U.cartan a) (U.root i),U.eig,column,column,map_smul]
  rfl

lemma diagonal_row (U : RootBasis S.V L J) (i : J) (a : L) :
    (column S.V (U.E i))ᴴ * cartan U (adjointRep S) a =
      (U.w a i:ℂ) • (column S.V (U.E i))ᴴ := by
  have hh := congrArg Matrix.conjTranspose (diagonal_column U i a)
  rwa [Matrix.conjTranspose_mul,cartan_star S.cV_pos.ne',Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal] at hh

lemma killed (ha : A ∈ lieImage S.V) (he : adM A (U.E i) = 0) :
    send S.V (adjointRep S) A * column S.V (U.E i) = 0 := by
  rw [send_column ha (U.root i),he,column,map_zero]
  rfl

theorem common_highest (h : RootFrame U ρ)
    (hh : ∀ δ, (adM (U.E δ) (U.E i) = 0 ∧ adM (U.E δ) (U.E j) = 0) ∨
      (adM (U.F δ) (U.E i) = 0 ∧ adM (U.F δ) (U.E j) = 0)) : i = j := by
  have hf (δ : J) (l : J) (he : adM (U.F δ) (U.E l) = 0) :
      (raiseOp U (adjointRep S) δ)ᴴ * column S.V (U.E l) = 0 := by
    rw [raiseOp,← send_star S.cV_pos.ne' (U.root δ)]
    exact killed (U.F_mem δ) he
  have ho : (column S.V (U.E i))ᴴ * column S.V (U.E j) ≠ 0 := by
    refine overlap (V:=adjointRep S) (fun hz => root_nonzero h i (by
      simpa using congrArg Matrix.conjTranspose hz)) (root_nonzero h j)
      (send_span (U:=U) S.cV_pos.ne'
        (fun a => Submodule.mem_sup_left ⟨_,diagonal_row U i a⟩) (fun δ => ?_) (fun δ => ?_))
    · rcases hh δ with ⟨_,hz⟩ | ⟨hz,_⟩
      · exact Submodule.mem_sup_right ⟨send_mem _,killed (U.root δ) hz⟩
      exact Submodule.mem_sup_left ⟨0,by simpa using congrArg Matrix.conjTranspose (hf δ i hz)⟩
    rcases hh δ with ⟨hz,_⟩ | ⟨_,hz⟩
    · have he : raiseOp U (adjointRep S) δ * column S.V (U.E i) = 0 := killed (U.root δ) hz
      exact Submodule.mem_sup_left ⟨0,by simpa using congrArg Matrix.conjTranspose he⟩
    exact Submodule.mem_sup_right ⟨lieImage_star (send_mem _),hf δ j hz⟩
  apply h.distinct
  funext a
  change U.w a i = U.w a j
  apply Complex.ofReal_injective
  apply smul_left_injective ℂ ho
  dsimp only
  rw [← Matrix.smul_mul,← diagonal_row U i a,Matrix.mul_assoc,diagonal_column,Matrix.mul_smul]

end Branching
end Kpz.ThermalCurrent

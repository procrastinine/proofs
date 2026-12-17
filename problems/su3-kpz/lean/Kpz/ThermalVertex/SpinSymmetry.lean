import Kpz.Yangian.ThreeSites
import Kpz.Yangian.Symmetry
import Kpz.ThermalCurrent.AdjointBlock

/-!
# A single spin multiplet from exchange symmetry

If every invariant two-site operator is symmetric under interchange,
an equivariant linear map on one site must take spin to a common
multiple of spin. Contracting a putative second multiplet with the
first spin on the other site would give an asymmetric invariant.
This argument does not need the rest of the endomorphism
representation to be multiplicity free.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}


/-- Only the adjoint is required to occur once. -/
def SingleSpin (A : Rep G α) : Prop :=
  ∀ E : Module.End ℂ (Matrix α α ℂ), ThermalCurrent.Covariant A E →
    ∃ z : ℂ, ∀ v, E (A.act v) = z • A.act v

theorem singleSpin_of_sectors (S : LaxData.Sectors A.T) (ha : A.cT ≠ 0) :
    SingleSpin A := fun _ h => h.act S ha

theorem invariant_image {E : Module.End ℂ (One d)} (he : ThermalCurrent.Covariant V E) :
    Invariant V (auxSum V fun a => E (V.T a)) := by
  intro a
  symm
  rw [← sub_eq_zero, ← ad_apply]
  have e (b : Fin N) : adM (V.T a) (E (V.T b)) = E (adM (V.T a) (V.T b)) :=
    (LinearMap.congr_fun (he a) (V.T b)).symm
  simp only [auxSum,map_sum,ad_kron,e]
  simp only [ad_apply, V.comm, smul_kronecker, kronecker_smul, map_sum, map_smul,
    sum_kron, kron_sum, smul_sum, smul_smul, Finset.sum_add_distrib]
  exact antisymm_contraction (G := G) a (fun b c => V.T b ⊗ₖ E (V.T c))

theorem singleSpin_of_flip (hv : V.cT ≠ 0)
    (hf : ∀ X, Invariant V X → Yangian.flip X = X) : SingleSpin V := by
  intro E he
  obtain ⟨z,hz⟩ := he.compressed
  have hb (b a : Fin N) :
      ntr (V.T b * E (V.T a)) = if a = b then z else 0 := by
    have h := congrFun (hz (fun i => if a = i then 1 else 0)) b
    rw [V.lc_single, one_smul, Pi.smul_apply, smul_eq_mul] at h
    simp only [mul_ite, mul_one, mul_zero] at h
    exact h
  have ht (b : Fin N) : E (V.T b) = (z / V.cT) • V.T b := by
    have h := auxSum_component V (fun a => E (V.T a)) b
    rw [← hf _ (invariant_image he)] at h
    rw [auxSum,map_sum,Finset.mul_sum, show ∀ X : Fin N → Two d,
      trL (∑ a, X a) = ∑ a, trL (X a) from fun X => map_sum trLL X _] at h
    simp only [flip_kron,← mul_kronecker_mul,
      Matrix.one_mul,trL_kron,hb,ite_smul,zero_smul,Finset.sum_ite_eq',mem_univ,
      ite_true] at h
    apply smul_right_injective (One d) (Complex.ofReal_ne_zero.mpr hv)
    dsimp only
    rw [← h,smul_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hv)]
  refine ⟨z / V.cT,fun v => ?_⟩
  simp only [Rep.act,map_sum,map_smul,ht,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem singleSpin_of_commutative (hv : V.cT ≠ 0)
    (hc : ∀ X Y, Invariant V X → Invariant V Y → Commute X Y) : SingleSpin V := by
  apply singleSpin_of_flip hv
  intro X hi
  have hs : Invariant V swapM := by
    intro b
    have h := flip_swap (V.T b ⊗ₖ 1 + 1 ⊗ₖ V.T b)
    rw [map_add,flip_kron,flip_kron, add_comm] at h
    nth_rw 2 [h]
    rw [Matrix.mul_assoc _ swapM, swapM_mul_swapM, Matrix.mul_one]
  rw [flip_swap,(hc swapM X hs hi).eq,Matrix.mul_assoc,swapM_mul_swapM,Matrix.mul_one]

end Kpz.ThermalVertex

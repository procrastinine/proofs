import Kpz.Profile.WavePotentialForm

/-!
# Summing the estimates over Casimir eigenspaces

A conjugated auxiliary observable has the original Casimir under the
total generators on the two spaces. Projection on an output auxiliary
eigenspace preserves that total Casimir. The images of different input
eigenspaces are consequently orthogonal even after the projection.
-/
noncomputable section
open Matrix
open scoped Kronecker
namespace Kpz.Profile.Casimir

open Kpz.CurrentBound Kpz.LaxFamily
variable {α : Type} [Fintype α] [DecidableEq α]
variable {N d : ℕ} {S : Kpz.LaxFamily.Setting N d}
variable {R : Matrix (α × Fin d) (α × Fin d) ℂ}
variable (A : Rep S.𝔤 α)

def total (b : Fin N) := A.T b ⊗ₖ 1 + 1 ⊗ₖ S.V.T b

lemma total_hermitian (b : Fin N) : (total A b)ᴴ = total A b := by
  rw [total,conjTranspose_add,first_hermitian,second_hermitian]

lemma total_commutator (b : Fin N) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    adM (total A b) X = adM (A.T b ⊗ₖ 1) X + adM (1 ⊗ₖ S.V.T b) X := by
  simp only [total,adM_apply'',Matrix.add_mul,Matrix.mul_add]
  abel

lemma part_intertwines (j : Mode A) (b : Fin N)
    (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    part A j (adM (total A b) X) = adM (total A b) (part A j X) := by
  have h : part A j ∘ₗ adM (total A b) = adM (total A b) ∘ₗ part A j := by
    refine tensor_ext fun U V => ?_
    simp only [LinearMap.comp_apply,total_commutator,ad_first,ad_second,map_add,
      part,liftLin_apply,liftL_kron,component_equivariant]
  exact LinearMap.congr_fun h X

lemma total_symm (X Y : Matrix (α × Fin d) (α × Fin d) ℂ) :
    pair X (operator (total A) Y) = pair (operator (total A) X) Y := by
  rw [operator_apply,operator_apply,pair_sum,pair_sum_left]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pair_ad _ _ _ (total_hermitian A b),pair_ad _ _ _ (total_hermitian A b)]

variable {A}

lemma total_mode (hu : Rᴴ*R = 1) (hv : R*Rᴴ = 1)
    (hJ : ∀ b, R*total A b = total A b*R)
    (i j : Mode A) (Y : Matrix α α ℂ) :
    let X := part A j (vcj R (component A i Y))
    operator (total A) X = (value A i:ℂ) • X := by
  intro X
  have he (b : Fin N) (Z : Matrix α α ℂ) :
      adM (total A b) (part A j (vcj R Z)) =
        part A j (vcj R (adM (A.T b) Z)) := by
    rw [← part_intertwines]
    exact congrArg (part A j) (vcj_adM hu hv (T := A.T) (D := S.V.T) hJ b Z).symm
  unfold X
  rw [operator_apply]
  simp only [he,← map_sum,← casimir_eq,component_eigen,map_smul]

lemma mode_orthogonal (hu : Rᴴ*R = 1) (hv : R*Rᴴ = 1)
    (hJ : ∀ b, R*total A b = total A b*R)
    {i i' : Mode A} (hi : i ≠ i') (j : Mode A) (Y : Matrix α α ℂ) :
    pair (part A j (vcj R (component A i Y))) (part A j (vcj R (component A i' Y))) = 0 := by
  have h := total_symm A (part A j (vcj R (component A i Y)))
    (part A j (vcj R (component A i' Y)))
  rw [total_mode hu hv hJ,total_mode hu hv hJ,pair_smul,pair_smul_left,
    ← sub_eq_zero,← sub_mul] at h
  exact (mul_eq_zero.mp h).resolve_left
    (sub_ne_zero.mpr (fun he => hi (value_injective A he.symm)))

private lemma hn_sum_of_orthogonal {ι : Type*} [Fintype ι] (Z : ι → Matrix α α ℂ)
    (h : ∀ i j, i ≠ j → pair (Z i) (Z j) = 0) :
    hn (∑ i, Z i)^2 = ∑ i, hn (Z i)^2 := by
  rw [← pair_self,pair_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair_sum_left,Finset.sum_eq_single i,pair_self]
  · exact fun j _ hj => h j i hj
  · simp

theorem joint_decompose (hu : Rᴴ*R = 1) (hv : R*Rᴴ = 1)
    (hJ : ∀ b, R*total A b = total A b*R) (W : ℝ) (Y : Matrix α α ℂ) :
    jointForm A W (vcj R Y) = ∑ i, jointForm A W (vcj R (component A i Y)) := by
  unfold jointForm
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  conv_lhs => rw [← component_sum A Y,map_sum,map_sum]
  exact hn_sum_of_orthogonal _ (fun _ _ hi => mode_orthogonal hu hv hJ hi j Y)

end Kpz.Profile.Casimir

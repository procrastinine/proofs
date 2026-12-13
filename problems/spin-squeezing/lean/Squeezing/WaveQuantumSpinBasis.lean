module

public import Squeezing.WaveQuantumSpinTransfer
public import Squeezing.WaveQuantumVacuum
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-!
# Reading exact spin excitations in a number basis
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open WaveLocalization Filter
open scoped Topology InnerProductSpace
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] {A : Spins ι (E →L[ℂ] E)} {G : Bonds ι}
variable {s t ε K : ℝ}

variable {X Y : E →L[ℂ] E} {v : E}

def fixed (X : E →L[ℂ] E) : Submodule ℂ E := (X-1).toLinearMap.ker

local instance complete (X : E →L[ℂ] E) : CompleteSpace (fixed X) := by
  have hh : IsClosed (fixed X : Set E) := (X-1).isClosed_ker
  exact hh.isComplete.completeSpace_coe

def pin (X : E →L[ℂ] E) := (fixed X).starProjection

omit [CompleteSpace E] in
theorem mem_fixed : v ∈ fixed X ↔ X v = v := by
  change X v-v=0 ↔ X v=v
  exact sub_eq_zero

theorem pin_mem (X : E →L[ℂ] E) (v : E) : pin X v ∈ fixed X :=
  Submodule.starProjection_apply_mem _ _

theorem pin_norm (X : E →L[ℂ] E) : ‖pin X‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact Submodule.norm_starProjection_apply_le _ _

theorem pin_commutes (hy : star Y = Y) (h : Commute Y X) : Commute Y (pin X) := by
  have hi (w : E) (hw : w ∈ fixed X) : Y w ∈ fixed X := by
    apply mem_fixed.mpr
    rw [←mul_apply_eq_comp,h.symm.eq,mul_apply_eq_comp,mem_fixed.mp hw]
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint Y from hy)
  apply ContinuousLinearMap.ext
  intro w
  change Y (pin X w) = (fixed X).starProjection (Y w)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hi _ (pin_mem _ _))
  intro z hz
  rw [←map_sub]
  exact (hs (w-pin X w) z).trans (Submodule.starProjection_inner_eq_zero w (Y z) (hi z hz))

theorem pin_orthogonal (hx : star X = X) {r : ℂ} (hr : r ≠ 1) (hv : X v = r • v)
    (w : E) : ⟪v,pin X w⟫_ℂ = 0 := by
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint X from hx)
  have he : ⟪X v,pin X w⟫_ℂ = ⟪v,X (pin X w)⟫_ℂ := hs _ _
  rw [hv,mem_fixed.mp (pin_mem X w),inner_smul_left] at he
  exact (mul_eq_zero.mp (show ((starRingEnd ℂ) r-1)*⟪v,pin X w⟫_ℂ = 0 by
    rw [sub_mul,he,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr (fun hh => hr (by simpa using congrArg (starRingEnd ℂ) hh)))

def coeff (e : HilbertBasis (Config ι) ℂ E) (x : E) (m : Config ι) := ⟪e m,x⟫_ℂ

omit [Fintype ι] [CompleteSpace E] in
theorem basis_inner (e : HilbertBasis (Config ι) ℂ E) (x y : E) :
    ∑' z, ⟪coeff e x z,coeff e y z⟫_ℂ = ⟪x,y⟫_ℂ := by
  simpa only [coeff,RCLike.inner_apply,inner_conj_symm,mul_comm] using e.tsum_inner_mul_inner x y

variable {e : HilbertBasis (Config ι) ℂ E}

/-- A local spin has its maximal longitudinal component on the vacuum.
An occupied level is an eigenvector with any other eigenvalue. -/
structure Polarized (A : Spins ι (E →L[ℂ] E)) (e : HilbertBasis (Config ι) ℂ E) : Prop where
  vacuum : ∀ i, A i .x (e 0) = e 0
  occupied : ∀ i m, 0 < m i → ∃ r : ℂ, r ≠ 1 ∧ A i .x (e m) = r • e m

omit [Fintype ι] in
theorem Polarized.excitation (h : Polarized A e) {i : ι} (ha : star (A i .x) = A i .x)
    (X : E →L[ℂ] E) {c : ℝ} (hx : ‖bracket X (pin (A i .x))‖ ≤ c) :
    Excitation i (coeff e (X (e 0))) c := by
  refine ⟨(norm_nonneg _).trans hx,?_⟩
  intro S
  let V := bracket X (pin (A i .x))
  have hp : pin (A i .x) (e 0) = e 0 :=
    Submodule.starProjection_eq_self_iff.mpr (mem_fixed.mpr (h.vacuum i))
  have he (m : Config ι) (hm : m ∈ S.filter (fun x => 0 < x i)) :
      coeff e (X (e 0)) m = ⟪e m,V (e 0)⟫_ℂ := by
    obtain ⟨r,hr,hv⟩ := h.occupied i m (mem_filter.mp hm).2
    unfold V
    rw [coeff,bracket,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
      hp,inner_sub_right,pin_orthogonal ha hr hv,sub_zero]
  rw [sum_congr rfl (g:=fun m => ‖⟪e m,V (e 0)⟫_ℂ‖^2) (fun m hm => by rw [he m hm])]
  apply (e.orthonormal.sum_inner_products_le _).trans
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (V.le_opNorm _).trans (by rw [e.orthonormal.norm_eq_one,mul_one]; exact hx)

end Spin
end Squeezing.WaveQuantum

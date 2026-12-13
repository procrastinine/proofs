module

public import Mbl.Grain.Filter
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Norm comparison on finite sets of Hilbert basis vectors

A uniform operator bound on the finite sections of an operator holds
on the whole Hilbert space. This will be applied to frequency cutoffs
with potentially unbounded energies.
-/

@[expose] public section

noncomputable section

namespace Mbl.Grain

open Matrix Complex Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator InnerProductSpace Topology

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (s : Finset ι)

def coefficients (x : E) : EuclideanSpace ℂ s :=
  WithLp.toLp 2 fun j => ⟪b j,x⟫_ℂ

def synthesize (x : EuclideanSpace ℂ s) : E := ∑ j : s, x.ofLp j • b j

def sectionOp (Y : E →L[ℂ] E) : Matrix s s ℂ :=
  Matrix.of fun i j => ⟪b i,Y (b j)⟫_ℂ

theorem coefficients_bound (x : E) : ‖coefficients b s x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  exact (b.orthonormal.comp (fun j : s => j.val) Subtype.val_injective).sum_inner_products_le x

theorem synthesize_norm (x : EuclideanSpace ℂ s) : ‖synthesize b s x‖ = ‖x‖ := by
  have he := (b.orthonormal.comp (fun j : s => j.val) Subtype.val_injective).inner_sum
    x.ofLp x.ofLp Finset.univ
  have hs : ⟪synthesize b s x,synthesize b s x⟫_ℂ = ⟪x,x⟫_ℂ := by
    rw [PiLp.inner_apply]
    simpa only [synthesize, Function.comp_apply, RCLike.inner_apply, mul_comm] using he
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hs
  have h : ‖synthesize b s x‖^2 = ‖x‖^2 := by exact_mod_cast hs
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _))
    (le_of_sq_le_sq h.ge (norm_nonneg _))

theorem inner_synthesize (x : EuclideanSpace ℂ s) (y : E) :
    ⟪synthesize b s x,y⟫_ℂ = ⟪x,coefficients b s y⟫_ℂ := by
  simp only [synthesize, sum_inner, inner_smul_left, PiLp.inner_apply, coefficients,
    RCLike.inner_apply, mul_comm]

variable [DecidableEq ι]

theorem section_apply (Y : E →L[ℂ] E) (x : EuclideanSpace ℂ s) :
    toEuclideanCLM (𝕜 := ℂ) (n := s) (sectionOp b s Y) x =
    coefficients b s (Y (synthesize b s x)) := by
  apply PiLp.ext
  intro i
  rw [ofLp_toEuclideanCLM]
  simp only [mulVec, dotProduct, sectionOp, Matrix.of_apply, coefficients, synthesize,
    map_sum, map_smul, inner_sum, inner_smul_right, WithLp.ofLp_toLp, mul_comm]

theorem section_bound (Y : E →L[ℂ] E) : ‖sectionOp b s Y‖ ≤ ‖Y‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [section_apply]
  exact (coefficients_bound b s _).trans ((Y.le_opNorm _).trans_eq
    (by rw [synthesize_norm]))

omit [DecidableEq ι] in
theorem tends_synthesis (x : E) :
    Tendsto (fun s : Finset ι => synthesize b s (coefficients b s x)) atTop (𝓝 x) := by
  refine (b.hasSum_repr x).congr (fun s => ?_)
  rw [← Finset.sum_attach]
  simp only [synthesize, coefficients, HilbertBasis.repr_apply_apply]
  rfl

theorem of_section_bound (Y : E →L[ℂ] E) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ s, ‖sectionOp b s Y‖ ≤ C) : ‖Y‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  have hi (z : E) : ‖⟪z,Y x⟫_ℂ‖ ≤ ‖z‖ * (C * ‖x‖) := by
    refine le_of_tendsto ((tends_synthesis b z).inner
      (Y.continuous.continuousAt.tendsto.comp (tends_synthesis b x))).norm ?_
    refine Eventually.of_forall fun s => ?_
    change ‖⟪synthesize b s (coefficients b s z),Y (synthesize b s (coefficients b s x))⟫_ℂ‖ ≤ _
    rw [inner_synthesize, ← section_apply]
    refine (norm_inner_le_norm _ _).trans
      (mul_le_mul (coefficients_bound b s _) ?_ (norm_nonneg _) (norm_nonneg _))
    refine ((toEuclideanCLM (𝕜 := ℂ) (n := s) (sectionOp b s Y)).le_opNorm _).trans ?_
    rw [l2_opNorm_toEuclideanCLM]
    exact mul_le_mul (h s) (coefficients_bound b s _) (norm_nonneg _) hc
  by_cases hx : Y x = 0
  · rw [hx, norm_zero]
    positivity
  have ht := hi (Y x)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
    sq] at ht
  exact le_of_mul_le_mul_left ht (norm_pos_iff.mpr hx)

end Mbl.Grain

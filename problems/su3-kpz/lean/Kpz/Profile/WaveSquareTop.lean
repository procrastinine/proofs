module

public import Kpz.Profile.WaveSquareIsometry
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# A direction witnessing the largest singular value

Take a unit vector attaining the norm of the adjoint and normalize
its image. The squared coordinate of a probe along this direction,
multiplied by the largest squared singular value, is a lower bound for
the squared length of the image of that probe.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Metric
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Kpz.Profile.UniformColour.Certificate.Square

private lemma attain {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T : E →L[ℂ] F) :
    ∃ v, ‖v‖ = 1 ∧ ‖T v‖ = ‖T‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨v,hv,hm⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) T.continuous.norm.continuousOn
  have hv₁ : ‖v‖ = 1 := by simpa using hv
  refine ⟨v,hv₁,le_antisymm (by simpa [hv₁] using T.le_opNorm v) ?_⟩
  exact ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    fun x hx => hm (by simpa using hx)

private lemma top_direction {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Nontrivial F]
    (T : E →L[ℂ] F) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ x : E, ‖T‖ * ‖⟪u,x⟫_ℂ‖ ≤ ‖T x‖ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  obtain ⟨v,hv,he⟩ := attain (ContinuousLinearMap.adjoint T)
  rw [LinearIsometryEquiv.norm_map] at he
  by_cases hz : ContinuousLinearMap.adjoint T v = 0
  · obtain ⟨u,hu⟩ := (NormedSpace.sphere_nonempty (x:=(0:E))).mpr zero_le_one
    refine ⟨u,by simpa using hu,fun x => ?_⟩
    rw [← he,hz,norm_zero,zero_mul]
    exact norm_nonneg _
  let y := ContinuousLinearMap.adjoint T v
  refine ⟨NormedSpace.normalize y,NormedSpace.norm_normalize hz,fun x => ?_⟩
  calc
    _ = ‖⟪‖y‖ • NormedSpace.normalize y,x⟫_ℂ‖ := by
      rw [← Complex.coe_smul,inner_smul_left,norm_mul,Complex.norm_conj,Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _),← he]
    _ = ‖⟪v,T x⟫_ℂ‖ := by
      rw [NormedSpace.norm_smul_normalize,ContinuousLinearMap.adjoint_inner_left]
    _ ≤ _ := by simpa [hv] using norm_inner_le_norm v (T x)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d p : ℕ} {X : Ω → Fin p → ℂ}

theorem UnitaryLaw.top (h : UnitaryLaw μ X) (hd : 0 < d)
    (M : Matrix (Fin d) (Fin p) ℂ) :
    ∃ f : Ω → ℝ, BetaLaw μ f 1 p ∧
      ∀ ω, 0 ≤ f ω ∧ ‖M‖^2 * f ω ≤ ∑ i, ‖(M *ᵥ X ω) i‖^2 := by
  have hp : 0 < p := by
    by_contra! hz
    have he : p = 0 := by omega
    subst p
    obtain ⟨ω,hω⟩ := h.unit.exists
    simp at hω
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero p := ⟨hp.ne'⟩
  let T := (toEuclideanLin (𝕜:=ℂ) (m:=Fin d) (n:=Fin p)).trans
    LinearMap.toContinuousLinearMap M
  obtain ⟨u,hu,hv⟩ := top_direction T
  let V : Matrix (Fin p) (Fin 1) ℂ := Matrix.of fun i _ => u i
  have hV : Vᴴ * V = 1 := by
    rw [columns_orthonormal,orthonormal_iff_ite]
    intro i j
    rw [ite_eq_left (Subsingleton.elim i j)]
    change ⟪u,u⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K,hu]
    norm_num
  refine ⟨_,BetaLaw.of_isometry h V hV (by decide),fun ω => ⟨Finset.sum_nonneg
    (fun _ _ => sq_nonneg _),?_⟩⟩
  have he := pow_le_pow_left₀ (by positivity) (hv (WithLp.toLp 2 (X ω))) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq (T _)] at he
  have hc : (Vᴴ *ᵥ X ω) 0 = ⟪u,WithLp.toLp 2 (X ω)⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    rfl
  rw [Fin.sum_univ_one,hc]
  exact he

end Kpz.Profile.UniformColour.Certificate.Square



module

public import Squeezing.MixedNoiseTransfer

@[expose] public section

/-!
# Preservation of the density and axial constraints

The Gaussian average sends positive trace-one spin operators to
positive trace-one operators. It preserves the hypotheses of the
transverse moment comparison, including a vanishing mean in the
other two directions and the exact axial second moment.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Exchange Conjecture Mixed FieldRotation MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal

variable {N : ℕ} {ρ : Op N}

theorem common_nonnegative (hρ : 0 ≤ ρ) (d : ℝ≥0) : 0 ≤ common d ρ := by
  have hi := rotation_integrable ρ d
  have hh (θ : ℝ) : (evolve (rot θ) ρ).IsPositive :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hρ).conj_adjoint (rot θ)
  rw [ContinuousLinearMap.nonneg_iff_isPositive,ContinuousLinearMap.isPositive_iff_complex]
  intro x
  let f θ := ⟪evolve (rot θ) ρ x,x⟫_ℂ
  have he : ⟪common d ρ x,x⟫_ℂ = ∫ θ, f θ ∂gaussianReal 0 d := by
    let L := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ (Space N) x)
    have ht : (∫ θ, ⟪x,evolve (rot θ) ρ x⟫_ℂ ∂gaussianReal 0 d) =
        ⟪x,common d ρ x⟫_ℂ := L.integral_comp_comm hi
    rw [←inner_conj_symm,←ht,←integral_conj]
    simp only [inner_conj_symm,f]
  have hp (θ : ℝ) := (ContinuousLinearMap.isPositive_iff_complex _).mp (hh θ) x
  have hf : (∫ θ, f θ ∂gaussianReal 0 d) =
      ((∫ θ, (f θ).re ∂gaussianReal 0 d : ℝ):ℂ) := by
    rw [←integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ => (hp θ).1.symm)
  rw [he,hf,RCLike.re_to_complex,Complex.ofReal_re]
  exact ⟨rfl,integral_nonneg fun θ => (hp θ).2⟩

theorem common_trace (ρ : Op N) (d : ℝ≥0) : basisTrace (common d ρ) = basisTrace ρ := by
  have hu (θ : ℝ) : star (rot θ) * (rot θ : Op N) = 1 := by
    apply element_ext
    intro x y
    rw [element,element,one_apply_eq_self,ContinuousLinearMap.star_eq_adjoint]
    change ⟪_,ContinuousLinearMap.adjoint (rot θ) (rot θ _)⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right,rot_inner]
  have hf (θ : ℝ) : readoutC 1 (evolve (rot θ) ρ) = basisTrace ρ := by
    change basisTrace (evolve (rot θ) ρ*1) = _
    rw [mul_one,evolve,GibbsSymmetry.cyclic,←mul_assoc,hu,one_mul]
  have he := (readoutC 1).integral_comp_comm (rotation_integrable ρ d)
  simp_rw [hf] at he
  change (∫ _ : ℝ, basisTrace ρ ∂gaussianReal 0 d) = basisTrace (common d ρ*1) at he
  rw [mul_one,integral_const,probReal_univ,one_smul] at he
  exact he.symm

/-- The mean is along the first axis and the axial second moment has
its polarized-product value. No size-independent contrast is required. -/
structure Centered (ρ : Op N) : Prop where
  size : 0 < N
  positive : 0 ≤ ρ
  trace : basisTrace ρ = 1
  y : mean ρ (jy N) = 0
  z : mean ρ (jz N) = 0
  axial : mean ρ ((jz N)^2) = N/4

theorem Centered.rotate (h : Centered ρ) (d : ℝ≥0) : Centered (common d ρ) := by
  refine ⟨h.size,common_nonnegative h.positive d,(common_trace ρ d).trans h.trace,
    average_plane h.y h.z d 1 0,?_,?_⟩
  · rw [←PathQuench.transverse_z,average_plane h.y h.z]
  · have hn := h.size
    have ht := average_secondZ ρ d
    rw [secondZ,secondZ,h.axial] at ht
    exact (mul_right_inj' (by positivity : (4:ℝ)/N ≠ 0)).mp ht

theorem Centered.polarized (h : Centered ρ) (d : ℝ≥0) (hp : magnetization ρ ≠ 0) :
    magnetization (common d ρ) ≠ 0 := by
  rw [average_magnetization h.y]
  exact mul_ne_zero (Real.exp_pos _).ne' hp

theorem Centered.plane (h : Centered ρ) {q : ℝ} :
    Witness ρ q ↔ magnetization ρ ≠ 0 ∧
      ∃ u v : ℝ, u^2 + v^2 = 1 ∧ secondY ρ*u^2 + 2*cross ρ*u*v + v^2 ≤
        q * magnetization ρ^2 :=
  witness_plane h.size h.y h.z (secondZ_eq h.size h.axial)

theorem Centered.contrast (h : Centered ρ) : magnetization ρ^2 ≤ 1 :=
  (density_bounds h.size h.positive h.trace).1

theorem Centered.cross_bound (h : Centered ρ) : cross ρ^2 ≤ N := by
  have hd := uncertainty h.size h.positive h.axial
  have hy := (density_bounds h.size h.positive h.trace).2.2.2.2
  linarith only [hd,hy,sq_nonneg (magnetization ρ)]

end Squeezing.MixedNoise

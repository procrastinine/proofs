import Kpz.ModeExclusion.ProjectedSignal

/-!
# Orthogonality of the first and third Gaussian polynomials

Polarizing the vanishing fourth cumulant of linear combinations
gives the equal-time orthogonality needed for the two cubic terms.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


lemma joint_scale (μ : Measure Ω) (X Y : Ω → ℝ) (t : ℝ) (a b : ℕ) :
    joint μ (t • X) Y a b = t^a * joint μ X Y a b := by
  simp only [joint,Pi.smul_apply,smul_eq_mul,mul_pow,mul_assoc,integral_const_mul]

theorem Normal.orthogonal (hx : HasLaw X (gaussianReal 0 r) μ)
    (hy : HasLaw Y (gaussianReal 0 r) μ)
    (h : ∀ t : ℝ, ∃ a : ℝ≥0, HasLaw (t • X + Y) (gaussianReal 0 a) μ) :
    (∫ ω, cubic r (X ω) * Y ω ∂μ) = 0 := by
  have he (t : ℝ) :
      t^3*(4*(joint μ X Y 3 1 - 3*(r:ℝ)*joint μ X Y 1 1)) +
      t^2*(6*(joint μ X Y 2 2 - (r:ℝ)^2) - 12*(joint μ X Y 1 1)^2) +
      t*(4*(joint μ X Y 1 3 - 3*(r:ℝ)*joint μ X Y 1 1)) = 0 := by
    obtain ⟨a,ha⟩ := h t
    have h₄ := (centered hx).fourth.const_smul t
    have h' := cumulant_zero ha
    rw [cumulant,raw4_add h₄ (centered hy).fourth,raw2_add h₄ (centered hy).fourth,
      raw_scale,raw_scale,fourth hx,fourth hy,second hx,second hy,joint_scale,joint_scale,
      joint_scale,joint_scale] at h'
    convert h' using 1
    ring
  rw [cubic_first hx hy]
  linarith only [he 1,he (-1),he 2]

theorem WhiteNoise.orthogonal {Z : ℝ → Ω → ℝ} (h : WhiteNoise μ Z r)
    (hn : ∀ x t : ℝ, ∃ a : ℝ≥0, HasLaw (t • Z 0 + Z x) (gaussianReal 0 a) μ)
    (x : ℝ) : ⟪h.triple.Z x,h.triple.U 0⟫ = 0 := by
  rw [real_inner_comm]
  simp only [triple,inner_cast,Function.comp_apply]
  exact Normal.orthogonal (h.marginal 0) (h.marginal x) (hn x)

end Kpz.ModeExclusion

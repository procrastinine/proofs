import Kpz.ModeExclusion.Variation

/-!
# Comparing quadratic variations on arbitrary Gaussian grids

Only orthogonality within each grid and joint Gaussianity between
the grids matter. One grid may move or change orientation. The
covariance tends to zero when one mesh size tends to zero and the
other grid is fixed.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


def JointNormal (μ : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  ∀ a b : ℝ, ∃ v : ℝ≥0, HasLaw (a • X + b • Y) (gaussianReal 0 v) μ

theorem Normal.wick (hx : HasLaw X (gaussianReal 0 1) μ)
    (hy : HasLaw Y (gaussianReal 0 1) μ) (h : JointNormal μ X Y) :
    (∫ ω, square 1 (X ω) * square 1 (Y ω) ∂μ) =
      2 * (∫ ω, X ω * Y ω ∂μ)^2 := by
  have h₁ := orthogonal hx hy (fun t => by simpa using h t 1)
  have h₂ := orthogonal hy hx (fun t => by simpa only [one_smul,add_comm] using h 1 t)
  have h₃ : (∫ ω, X ω * cubic 1 (Y ω) ∂μ) = 0 := by simpa only [mul_comm,NNReal.coe_one] using h₂
  obtain ⟨v,hv⟩ := h 1 (-1)
  rw [one_smul,neg_one_smul,← sub_eq_add_neg] at hv
  have he := cumulant_zero hv
  rw [change_cumulant hx hy] at he
  norm_num at he h₁
  linarith only [he,h₁,h₃]

namespace Standard

variable {p q : ℕ} {G : Fin p → Ω → ℝ} {J : Fin q → Ω → ℝ}
    (h : Standard μ G) (k : Standard μ J)

def first (h : Standard μ G) (i : Fin p) := (Normal.first_lp (h.normal i)).toLp (G i)

def second (h : Standard μ G) (i : Fin p) :=
  (show MemLp (square 1 ∘ G i) 2 μ from Normal.square_lp (h.normal i)).toLp _

include h

lemma first_norm (i : Fin p) : ‖h.first i‖^2 = 1 := by
  rw [← real_inner_self_eq_norm_sq,first,inner_cast]
  simpa only [raw,sq,NNReal.coe_one] using Normal.second (h.normal i)

omit [IsProbabilityMeasure μ] in
lemma first_orthogonal (i j : Fin p) (he : i ≠ j) : ⟪h.first i,h.first j⟫ = 0 := by
  rw [first,first,inner_cast]
  have h₁ := h.independent.indepFun he
  change ∫ ω, (G i * G j) ω ∂μ = 0
  rw [h₁.integral_mul_eq_mul_integral (h.normal i).aemeasurable.aestronglyMeasurable
    (h.normal j).aemeasurable.aestronglyMeasurable,(Normal.centered (h.normal i)).mean,zero_mul]

lemma variation_lp : MemLp (variation G) 2 μ :=
  h.centered.fourth.mono_exponent (by norm_num)

lemma variation_vec :
    h.variation_lp.toLp (variation G) = (Real.sqrt p)⁻¹ • ∑ i, h.second i := by
  have hx (i) : MemLp (square 1 ∘ G i) 2 μ := Normal.square_lp (h.normal i)
  have hs := memLp_finsetSum' univ (fun i _ => hx i)
  exact (MemLp.toLp_const_smul _ hs).trans (congrArg (_ • ·) (lp_sum hx univ hs).symm)

include k

lemma second_pair (hg : ∀ i j, JointNormal μ (G i) (J j)) (i j) :
    ⟪h.second i,k.second j⟫ = 2 * ⟪k.first j,h.first i⟫^2 := by
  rw [real_inner_comm (h.first i),first,first,inner_cast]
  exact (inner_cast (Normal.square_lp (h.normal i)) (Normal.square_lp (k.normal j))).trans <| Normal.wick (h.normal i) (k.normal j) (hg i j)

theorem comparison (hg : ∀ i j, JointNormal μ (G i) (J j)) :
    |∫ ω, variation G ω * variation J ω ∂μ| ≤
      (Real.sqrt p)⁻¹ * ((Real.sqrt q)⁻¹ * (2*q)) := by
  have hu : ∑ i, ∑ j, ⟪k.first j,h.first i⟫^2 ≤ (q:ℝ) := by
    rw [sum_comm,show (q:ℝ) = ∑ _j : Fin q, (1:ℝ) by simp]
    refine sum_le_sum fun j _ => ?_
    refine (orthogonal_projection zero_le_one h.first_orthogonal
      (fun i => (h.first_norm i).le) univ (k.first j)).trans ?_
    rw [k.first_norm,one_mul]
  rw [← inner_cast h.variation_lp k.variation_lp,h.variation_vec,k.variation_vec,
    real_inner_smul_left,real_inner_smul_right,sum_inner]
  simp only [inner_sum,h.second_pair k hg,← mul_sum]
  rw [abs_of_nonneg (by positivity)]
  gcongr

end Standard

theorem small_variation {p : ℕ → ℕ} {q : ℕ}
    {G : ∀ n, Fin (p n) → Ω → ℝ} {J : Fin q → Ω → ℝ}
    (h : ∀ n, Standard μ (G n)) (k : Standard μ J)
    (hg : ∀ n i j, JointNormal μ (G n i) (J j))
    (hp : Tendsto p atTop atTop) :
    Tendsto (fun n => ∫ ω, variation (G n) ω * variation J ω ∂μ) atTop (𝓝 0) := by
  have ht := ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hp)).inv_tendsto_atTop
    |>.mul_const ((Real.sqrt q)⁻¹ * (2*q)))
  rw [zero_mul] at ht
  exact squeeze_zero_norm (fun n => (h n).comparison k (hg n)) ht

end Kpz.ModeExclusion

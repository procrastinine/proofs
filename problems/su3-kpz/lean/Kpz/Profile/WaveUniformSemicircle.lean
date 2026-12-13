module

public import Kpz.Profile.WaveUniformHarmonic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Boundary comparison on the lower half disk

A scalar minor of a holomorphic matrix is contracted along the
diameter. Exponentiating the negative of a polynomial majorant
on the arc gives a scalar function bounded by one on the whole
boundary, so its real part cannot increase in the inward direction.
-/

@[expose] public section

noncomputable section

open Real Polynomial Set MeasureTheory Filter Metric
open scoped Polynomial Topology

namespace Kpz.Profile.UniformColour.Certificate.Angular.Arc

def lower : Set ℂ := closedBall 0 1 ∩ {z : ℂ | z.im ≤ 0}

lemma lower_mem {z : ℂ} : z ∈ lower ↔ ‖z‖ ≤ 1 ∧ z.im ≤ 0 := by
  simp [lower]

lemma lower_compact : IsCompact lower :=
  (isCompact_closedBall _ _).inter_right (isClosed_le Complex.continuous_im continuous_const)

lemma lower_convex : Convex ℝ lower :=
  (convex_closedBall _ _).inter (convex_halfSpace_le Complex.imLm.isLinear _)

lemma lower_diameter {t : ℝ} (ht : |t| ≤ 1) : (t:ℂ) ∈ lower := by
  simp [lower_mem,ht]

lemma lower_arc {θ : ℝ} (ht : θ ∈ Icc (0:ℝ) π) : arc θ ∈ lower := by
  rw [lower_mem,arc_norm,(arc_parts _).2]
  exact ⟨le_rfl,neg_nonpos.mpr (sin_nonneg_of_mem_Icc ht)⟩

lemma boundary {z : ℂ} (hz : z ∈ frontier lower) :
    (∃ t : ℝ, |t| ≤ 1 ∧ z = (t:ℂ)) ∨ ∃ θ ∈ Icc (0:ℝ) π, z = arc θ := by
  rw [frontier,lower_compact.isClosed.closure_eq] at hz
  obtain ⟨hn,hi⟩ := lower_mem.mp hz.1
  have hq := (Complex.abs_re_le_norm z).trans hn
  rcases hi.eq_or_lt with he|he
  · exact .inl ⟨z.re,hq,Complex.ext rfl (by simpa using he)⟩
  right
  have hu : ‖z‖ = 1 := by
    by_contra h
    apply hz.2
    rw [lower,interior_inter]
    refine ⟨?_,?_⟩
    · rw [mem_interior_iff_mem_nhds]
      exact mem_of_superset (Metric.isOpen_ball.mem_nhds
        (show z ∈ ball (0:ℂ) 1 by simpa using lt_of_le_of_ne hn h)) ball_subset_closedBall
    rw [mem_interior_iff_mem_nhds]
    exact mem_of_superset ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds he)
      (fun _ hy => le_of_lt hy)
  refine ⟨arccos z.re,⟨arccos_nonneg _,arccos_le_pi _⟩,Complex.ext ?_ ?_⟩
  · rw [(arc_parts _).1, Real.cos_arccos (abs_le.mp hq).1 (abs_le.mp hq).2]
  have h₂ : ‖z‖^2 = 1 := by rw [hu,one_pow]
  rw [Complex.sq_norm,Complex.normSq_apply] at h₂
  rw [(arc_parts _).2,sin_arccos,show 1-z.re^2 = z.im^2 by linarith only [h₂],
     Real.sqrt_sq_eq_abs,abs_of_nonpos hi,neg_neg]

private lemma normal {F : ℂ → ℂ} {a : ℝ} (hd : HasDerivAt F (Complex.I*a) 0)
    (hz : F 0 = 1) (hb : ∀ z ∈ lower, ‖F z‖ ≤ 1) : a ≤ 0 := by
  let G := fun z : ℂ => -Complex.I*z
  have hG : HasDerivAt G (-Complex.I) (0:ℂ) := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℂ)).const_mul (-Complex.I)
  have hh : HasDerivAt (F ∘ G) a ((0:ℝ):ℂ) := by
    have h₁ : HasDerivAt F (Complex.I*a) (G 0) := by simpa only [G,mul_zero] using hd
    rw [Complex.ofReal_zero]
    convert h₁.comp (0:ℂ) hG using 1
    rw [mul_right_comm, mul_neg,Complex.I_mul_I,neg_neg,one_mul]
  have ht := hh.real_of_complex.tendsto_slope_zero_right
  rw [Complex.ofReal_re] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show (0:ℝ)<1 by norm_num))] with t ht hu
  change 0 < t at ht
  change t < 1 at hu
  have hs : G t ∈ lower := by
    rw [lower_mem]
    simp [G,abs_of_pos ht,ht.le,hu.le]
  simp only [smul_eq_mul,zero_add,Function.comp_apply, Complex.ofReal_zero,
    show G 0 = 0 by simp [G],hz,Complex.one_re]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le)
    (sub_nonpos.mpr ((Complex.re_le_norm _).trans (hb _ hs)))

/-- Scalar holomorphic data for an exterior minor. The derivative is
in units of the disk radius. -/
structure Minor (F : ℂ → ℂ) (a : ℝ) : Prop where
  regular : ContDiffOn ℂ 1 F lower
  centre : F 0 = 1
  derivative : HasDerivAt F (Complex.I*a) 0
  diameter : ∀ t : ℝ, |t| ≤ 1 → ‖F t‖ ≤ 1

variable {F : ℂ → ℂ} {a : ℝ}

lemma Minor.growth (h : Minor F a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ ∈ Icc (0:ℝ) π, ‖F (arc θ)‖ ≤ exp (M*sin θ) := by
  obtain ⟨K,hK⟩ := (h.regular.restrict_scalars ℝ).exists_lipschitzOnWith
    one_ne_zero lower_convex lower_compact
  refine ⟨K,K.coe_nonneg,?_⟩
  intro θ hθ
  have hl := hK.dist_le_mul _ (lower_arc hθ) _ (lower_diameter (abs_cos_le_one θ))
  have he : dist (arc θ) (cos θ:ℂ) = sin θ := by
    rw [Complex.dist_eq,Complex.norm_eq_sqrt_sq_add_sq,Complex.sub_re,Complex.sub_im,
      (arc_parts _).1,(arc_parts _).2,Complex.ofReal_re,Complex.ofReal_im,sub_self,sub_zero,
      neg_sq,zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_sq (sin_nonneg_of_mem_Icc hθ)]
  rw [he,Complex.dist_eq] at hl
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add hl (h.diameter _ (abs_cos_le_one θ))).trans (Real.add_one_le_exp _))

lemma Minor.polynomial (h : Minor F a) (p : ℝ[X])
    (hb : ∀ θ ∈ Icc (0:ℝ) π, ‖F (arc θ)‖ ≤ exp (p.eval (cos θ)*sin θ)) :
    a ≤ coefficient p := by
  obtain ⟨G,hG,hG₀,hG',hGx,hGy⟩ := lift p
  let W := fun z => F z * Complex.exp (-G z)
  have h₁ : DiffContOnCl ℂ W lower := by
    apply DifferentiableOn.diffContOnCl
    rw [lower_compact.isClosed.closure_eq]
    exact (h.regular.differentiableOn one_ne_zero).mul hG.neg.cexp.differentiableOn
  have h₂ : ∀ z ∈ frontier lower, ‖W z‖ ≤ 1 := by
    intro z hz
    unfold W
    rw [norm_mul,Complex.norm_exp,Complex.neg_re]
    rcases boundary hz with ⟨t,ht,rfl⟩|⟨θ,hθ,rfl⟩
    · simpa only [hGx,neg_zero,Real.exp_zero,mul_one] using h.diameter t ht
    rw [hGy,Real.exp_neg,← div_eq_mul_inv]
    exact div_le_one_of_le₀ (hb _ hθ) (Real.exp_pos _).le
  have h₃ : HasDerivAt W (Complex.I*((a-coefficient p:ℝ):ℂ)) 0 := by
    convert h.derivative.mul hG'.neg.cexp using 1
    simp [h.centre,hG₀,mul_add,sub_eq_add_neg]
  apply sub_nonpos.mp
  refine normal h₃ (by simp [W,h.centre,hG₀]) ?_
  intro z hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le lower_compact.isBounded h₁ h₂ (subset_closure hz)

end Kpz.Profile.UniformColour.Certificate.Angular.Arc

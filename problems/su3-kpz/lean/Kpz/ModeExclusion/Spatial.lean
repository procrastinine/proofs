import Kpz.ModeExclusion.Pulse

/-!
# Uniform spatial pairings from the equal-time law

A centered observable of a white-noise block is orthogonal to its
translates by at least the length of the block. This bounds the
variance of any spatial pulse average. Applying Cauchy–Schwarz across
two times gives a uniform bound for the velocity test, without any
dynamical estimates.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {r M : ℝ} {A B : ℝ → H}

structure WhiteBlock (A : ℝ → H) (r M : ℝ) : Prop where
  continuous : Continuous A
  bound : ∀ x, ‖A x‖ ^ 2 ≤ M
  disjoint : ∀ x y, r ≤ |x-y| → ⟪A x, A y⟫ = 0

lemma WhiteBlock.nonnegative (h : WhiteBlock A r M) : 0 ≤ M :=
  (sq_nonneg _).trans (h.bound 0)

lemma WhiteBlock.cross (ha : WhiteBlock A r M) (hb : WhiteBlock B r M) (x y : ℝ) :
    |⟪A x,B y⟫| ≤ M := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖A x‖ - ‖B y‖),ha.bound x,hb.bound y]

namespace Pulse

variable (P : Pulse)

def average (A : ℝ → H) (x d : ℝ) : H := ∫ z, A (x + d*z) ∂P.μ

lemma integrable_average (ha : WhiteBlock A r M) (x d : ℝ) :
    Integrable (fun z => A (x + d*z)) P.μ :=
  Integrable.of_bound (ha.continuous.comp (by fun_prop : Continuous fun z => x + d*z)
    ).aestronglyMeasurable (Real.sqrt M)
      (Eventually.of_forall fun z => Real.le_sqrt_of_sq_le (ha.bound _))

variable [CompleteSpace H]

lemma average_kernel (ha : WhiteBlock A r M) (hr : 0 < r)
    (x : ℝ) {d : ℝ} (hd : 0 < d) (z : ℝ) :
    |⟪A (x+d*z), P.average A x d⟫| ≤ M * (P.K*(r/d)) := by
  let S := Set.Icc (z-r/d) (z+r/d)
  let g := fun u => ⟪A (x+d*z), A (x+d*u)⟫
  have hs : MeasurableSet S := measurableSet_Icc
  have he : g = S.indicator g := by
    ext u : 1
    by_cases h : u ∈ S
    · rw [Set.indicator_of_mem h]
    rw [Set.indicator_of_notMem h]
    apply ha.disjoint
    change ¬ (z-r/d ≤ u ∧ u ≤ z+r/d) at h
    rw [le_abs]
    by_cases e : z-r/d ≤ u
    · right
      have he := (div_lt_iff₀ hd).mp (by linarith [lt_of_not_ge (fun v => h ⟨e,v⟩)] :
        r/d < u-z)
      linarith
    · left
      have he := (div_lt_iff₀ hd).mp (show r/d < z-u by linarith)
      linarith
  rw [average,← integral_inner (P.integrable_average ha x d),← Real.norm_eq_abs]
  change ‖∫ u, g u ∂P.μ‖ ≤ _
  rw [he,integral_indicator hs]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    (C:=M) (fun u _ => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact ha.cross ha _ _
  · exact mul_le_mul_of_nonneg_left (P.concentration z (r/d) (by positivity)) ha.nonnegative

lemma average_variance (ha : WhiteBlock A r M) (hr : 0 < r)
    (x : ℝ) {d : ℝ} (hd : 0 < d) :
    d * ‖P.average A x d‖^2 ≤ M * P.K * r := by
  have hu : ∀ᵐ z ∂P.μ, ‖⟪P.average A x d, A (x+d*z)⟫‖ ≤ M * (P.K*(r/d)) := by
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,real_inner_comm]
    exact P.average_kernel ha hr x hd z
  have h := norm_integral_le_of_norm_le_const hu
  rw [integral_inner (P.integrable_average ha x d)] at h
  change ‖⟪P.average A x d,P.average A x d⟫‖ ≤ _ at h
  rw [real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _)] at h
  simp [measureReal_def] at h
  refine (mul_le_mul_of_nonneg_left h hd.le).trans (le_of_eq ?_)
  field_simp

def cross (A B : ℝ → H) (x d : ℝ) (z : ℝ × ℝ) :=
  ⟪A (x+d*z.1),B (0+d*z.2)⟫

omit [CompleteSpace H] in
lemma integrable_cross (ha : WhiteBlock A r M) (hb : WhiteBlock B r M)
    (x d : ℝ) : Integrable (cross A B x d) (P.μ.prod P.μ) := by
  refine Integrable.of_bound ?_ M (Eventually.of_forall fun z => ?_)
  · apply Continuous.aestronglyMeasurable
    exact (ha.continuous.comp (by fun_prop : Continuous fun z : ℝ × ℝ => x+d*z.1)).inner
      (hb.continuous.comp (by fun_prop : Continuous fun z : ℝ × ℝ => 0+d*z.2))
  · rw [Real.norm_eq_abs]
    exact ha.cross hb _ _

lemma average_inner (ha : WhiteBlock A r M) (hb : WhiteBlock B r M)
    (x d : ℝ) : (∫ z, cross A B x d z ∂P.μ.prod P.μ) =
      ⟪P.average A x d,P.average B 0 d⟫ := by
  let a := fun z => A (x+d*z)
  let b := fun z => B (0+d*z)
  have h : Integrable (fun z => ⟪a z.1,b z.2⟫) (P.μ.prod P.μ) :=
    P.integrable_cross ha hb x d
  change (∫ z, ⟪a z.1,b z.2⟫ ∂P.μ.prod P.μ) = _
  rw [integral_prod _ h]
  have hi : Integrable b P.μ := P.integrable_average hb _ _
  simp_rw [integral_inner hi,real_inner_comm _ (a _)]
  rw [integral_inner (show Integrable a P.μ from P.integrable_average ha _ _),real_inner_comm]
  rfl

theorem integrated_cross (hr : 0 < r)
    (ha : WhiteBlock A r M) (hb : WhiteBlock B r M)
    (x : ℝ) {d : ℝ} (hd : 0 < d) :
    |d * ∫ z, cross A B x d z ∂P.μ.prod P.μ| ≤ M * P.K * r := by
  have e' := P.average_inner ha hb x d
  rw [e',abs_mul,abs_of_pos hd]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hd.le).trans ?_
  nlinarith [mul_nonneg hd.le (sq_nonneg (‖P.average A x d‖ - ‖P.average B 0 d‖)),
    P.average_variance ha hr x hd,P.average_variance hb hr 0 hd]

end Pulse
end Kpz.ModeExclusion

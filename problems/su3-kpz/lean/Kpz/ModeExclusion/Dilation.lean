import Kpz.ModeExclusion.Flat

/-!
# Weighted integrals of a dilated profile

The kernel at scale L is a superposition of translates of its
equal-time profile G, with signed integrable weights f. Separating
the two integrations gives one fixed majorant for all scales.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion



abbrev plane := (volume : Measure ℝ).prod (volume : Measure ℝ)

def tilt (f G : ℝ → ℝ) (L : ℝ) (z : ℝ × ℝ) : ℝ :=
  f z.1 * G (z.2 - L*z.1)

structure Profile (f G : ℝ → ℝ) : Prop where
  weight : Measurable f
  finite : Integrable f
  mass : (∫ y, f y) = 1
  kernel : Measurable G
  area : Integrable G

variable {f G : ℝ → ℝ}

namespace Profile

variable (h : Profile f G)
include h

lemma tilt_integrable (L : ℝ) : Integrable (tilt f G L) plane := by
  have hm : Measurable (tilt f G L) :=
    (h.weight.comp measurable_fst).mul (h.kernel.comp
      (show Measurable (fun z : ℝ × ℝ => z.2-L*z.1) by fun_prop))
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨Eventually.of_forall fun y => (h.area.comp_sub_right _).const_mul (f y),?_⟩
  refine (h.finite.norm.mul_const (∫ u, ‖G u‖)).congr (Eventually.of_forall fun y => ?_)
  simp only [tilt,norm_mul]
  rw [integral_const_mul,integral_sub_right_eq_self (fun u => ‖G u‖)]

lemma integrable {C : ℝ → ℝ} {L : ℝ}
    (he : ∀ x, C x = ∫ y, f y * G (x-L*y)) :
    Integrable C :=
  (h.tilt_integrable L).integral_prod_right.congr (Eventually.of_forall fun x => (he x).symm)

/-- The test function K may depend on the scale and have either sign. -/
lemma weighted {C K : ℝ → ℝ} {L M : ℝ}
    (he : ∀ x, C x = ∫ y, f y * G (x-L*y))
    (hm : Measurable K) (hb : ∀ x, ‖K x‖ ≤ M) :
    (∫ x, K x * C x) =
      ∫ z : ℝ × ℝ, K (z.2+L*z.1) * (f z.1 * G z.2) ∂plane := by
  have hi : Integrable (fun z : ℝ × ℝ => K z.2 * tilt f G L z) plane :=
    (h.tilt_integrable L).bdd_mul (hm.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => hb z.2)
  have hi' : Integrable (fun z : ℝ × ℝ => K (z.2+L*z.1) * (f z.1 * G z.2)) plane :=
    (h.finite.mul_prod h.area).bdd_mul (hm.comp
      (show Measurable (fun z : ℝ × ℝ => z.2+L*z.1) by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun z => hb _)
  calc
    _ = ∫ z : ℝ × ℝ, K z.2 * tilt f G L z ∂plane := by
      rw [integral_prod_symm _ hi]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only [tilt]
        rw [he,integral_const_mul])
    _ = _ := by
      rw [integral_prod _ hi,integral_prod _ hi']
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only [tilt]
      rw [← integral_add_right_eq_self
        (fun u => K u * (f y * G (u - L*y))) (L*y)]
      simp

lemma base_mass :
    (∫ z : ℝ × ℝ, f z.1 * G z.2 ∂plane) = ∫ x, G x := by
  rw [integral_prod _ (h.finite.mul_prod h.area)]
  simp only [integral_const_mul,integral_mul_const,h.mass,one_mul]

lemma weighted_limit {u : ℝ → ℝ × ℝ → ℝ} {A M : ℝ}
    (hm : ∀ᶠ t in atTop, Measurable (u t))
    (hb : ∀ᶠ t in atTop, ∀ z, ‖u t z‖ ≤ M)
    (hu : ∀ z, Tendsto (fun t => u t z) atTop (𝓝 A)) :
    Tendsto (fun t => ∫ z : ℝ × ℝ, u t z * (f z.1 * G z.2) ∂plane)
      atTop (𝓝 (A * ∫ x, G x)) := by
  rw [← h.base_mass,← integral_const_mul]
  have hi := h.finite.mul_prod h.area
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ × ℝ => M * ‖f z.1 * G z.2‖)
    (hm.mono fun t ht => ht.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    ?_ (hi.norm.const_mul M) (Eventually.of_forall fun z => (hu z).mul_const _)
  filter_upwards [hb] with t ht
  exact Eventually.of_forall fun z => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ht z) (norm_nonneg _)

end Profile

end Kpz.ModeExclusion

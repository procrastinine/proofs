import Kpz.Profile.WaveUniformRotated
import Kpz.Profile.WaveUniformSiteError

/-!
# Integrating a single fresh line

The next line along any fixed ordering is independent of the
frame and the lines already used. Locality lets us average it
first, even when the values also depend on the initial frame.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {p : Ω → ι → Line n} {U V : Ω → RotationGroup n}
  {L : List ι} {i : ι}

variable [IsProbabilityMeasure μ]

lemma Draw.average (h : Draw μ p U V) (hi : i ∉ L)
    (G : Trial n ι → Line n → ℝ) (hf : ∀ P, Supported L (fun q => G q P))
    (hm : Measurable (Function.uncurry G))
    (hg : Integrable (fun x => G (p x,U x) (p x i)) μ) :
    (∫ x, G (p x,U x) (p x i) ∂μ) =
      ∫ x, ∫ P, G (p x,U x) P ∂lineLaw n ∂μ := by
  classical
  have : Nonempty (Plane (Fin n)) := ⟨basePlane n⟩
  let restrict (q : Trial n ι) : Trial n ι :=
    (fun j => if j ∈ L then q.1 j else basePlane n,q.2)
  have hr : Supported L restrict := by
    intro a b W hab
    refine Prod.ext ?_ rfl
    funext j
    dsimp only [restrict]
    split
    · exact hab j ‹_›
    rfl
  have he : ∀ a W P, G (restrict (a,W)) P = G (a,W) P :=
    fun a W P => hf P _ _ _ (fun j hj => by simp [hj])
  have hmr : Measurable restrict := by
    refine Measurable.prodMk (Measurable.of_eval fun j => ?_) measurable_snd
    by_cases hj : j ∈ L
    · simpa only [ite_eq_left hj] using
        (show Measurable (fun q : Trial n ι => q.1 j) from
          (measurable_pi_apply j).comp measurable_fst)
    simp only [ite_eq_right hj]
    exact measurable_const
  let atI : Trial n ι → Line n := fun q => q.1 i
  have ht : Supported [i] atI := fun _ _ _ hq => hq _ (by simp)
  have hmt : Measurable atI := (measurable_pi_apply i).comp measurable_fst
  have hh := hr.independent ht hmr hmt (by simpa using hi) h
  have h' := independent_formula (hmr.comp h.seed) (h.line i).measurable hh hm
    (by simpa only [Function.uncurry,Function.comp_apply,he] using hg)
  simp only [Function.uncurry,Function.comp_apply,he] at h'
  refine h'.trans (integral_congr_ae (.of_forall fun x => ?_))
  have hw : Measurable (G (p x,U x)) := hm.comp (measurable_const.prodMk measurable_id)
  have hη := integral_map (μ := μ) (h.line i).measurable.aemeasurable hw.aestronglyMeasurable
  rw [(h.line i).map_eq] at hη
  exact hη.symm

lemma Draw.variance (h : Draw μ p U V) (hi : i ∉ L)
    {A : Trial n ι → ℝ} (ha : Supported L A) (ha' : Measurable A)
    (hA : MemLp (fun x => A (p x,U x)) 2 μ)
    (G : Trial n ι → Line n → ℝ) (hf : ∀ P, Supported L (fun q => G q P))
    (hm : Measurable (Function.uncurry G))
    (hG : MemLp (fun x => G (p x,U x) (p x i)) 2 μ)
    (hc : ∀ q, (∫ P, G q P ∂lineLaw n) = 0) :
    (∫ x, (A (p x,U x) + G (p x,U x) (p x i))^2 ∂μ) =
      (∫ x, A (p x,U x)^2 ∂μ) + ∫ x, ∫ P, (G (p x,U x) P)^2 ∂lineLaw n ∂μ := by
  have hm₁ : Measurable (Function.uncurry (fun q P => A q * G q P)) :=
    (ha'.comp measurable_fst).mul hm
  have h₁ := h.average hi (fun q P => A q * G q P)
    (fun P a b W e => congrArg₂ (· * ·) (ha a b W e) (hf P a b W e))
    hm₁ (hA.integrable_mul hG)
  have h₂ := h.average hi (fun q P => (G q P)^2)
    (fun P a b W e => congrArg (· ^ 2) (hf P a b W e)) (hm.pow_const 2) hG.integrable_sq
  simp only [integral_const_mul,hc,mul_zero,integral_zero] at h₁
  simp_rw [show ∀ a b : ℝ, (a+b)^2=a^2+b^2+2*(a*b) by intros; ring]
  have hf₁ : Integrable (fun x => A (p x,U x)^2 + G (p x,U x) (p x i)^2) μ :=
    hA.integrable_sq.add hG.integrable_sq
  have hf₂ : Integrable (fun x => 2*(A (p x,U x)*G (p x,U x) (p x i))) μ :=
    (hA.integrable_mul hG).const_mul 2
  rw [integral_add hf₁ hf₂,
    integral_const_mul,h₁,mul_zero,add_zero,integral_add hA.integrable_sq hG.integrable_sq,h₂]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne

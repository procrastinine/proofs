module

public import Kpz.Profile.WavePhaseList

/-!
# Mixed row derivatives in probability

The line used to conjugate the old word depends on the displacement.
A subsequence argument only requires this line to converge in probability.
The absence of orthogonal limiting pairs is an almost sure hypothesis.
The estimates for taking second moments are separate.
-/

@[expose] public section

noncomputable section

open Filter
open scoped ComplexConjugate Topology

namespace Kpz.Profile.PhaseWord

open MeasureTheory

variable {Ω α ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {l : Filter α} [l.IsCountablyGenerated]

lemma transfer_measure {E G : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace G]
    {X : α → Ω → E} {P : Ω → E} {Y : α → Ω → G} {Q : Ω → G}
    (hx : TendstoInMeasure μ X l P)
    (hm : ∀ a, AEStronglyMeasurable (Y a) μ)
    (h : ∀ s : ℕ → α, Tendsto s atTop l → ∀ᵐ ω ∂μ,
      Tendsto (fun n => X (s n) ω) atTop (𝓝 (P ω)) →
      Tendsto (fun n => Y (s n) ω) atTop (𝓝 (Q ω))) :
    TendstoInMeasure μ Y l Q := by
  intro ε hε
  apply tendsto_iff_seq_tendsto.mpr
  intro s hs
  suffices hc : TendstoInMeasure μ (Y ∘ s) atTop Q from hc ε hε
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => hm (s n))).mpr
  intro u hu
  obtain ⟨v,hv,hp⟩ := ((hx.comp hs).comp hu.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨v,hv,?_⟩
  have hsu := (hs.comp hu.tendsto_atTop).comp hv.tendsto_atTop
  filter_upwards [hp,h _ hsu] with ω hω hg
  exact hg hω

variable {F : Type*} [NormedRing F] [MeasurableSpace F] [BorelSpace F]

lemma inverse_measurable [CompleteSpace F] : Measurable (Ring.inverse : F → F) := by
  classical
  let U := {x : F | IsUnit x}
  have hU : MeasurableSet U := Units.isOpen.measurableSet
  have hc : ContinuousOn Ring.inverse U := by
    intro x hx
    obtain ⟨u,rfl⟩ := hx
    exact (NormedRing.inverse_continuousAt u).continuousWithinAt
  have he : (Ring.inverse : F → F) = U.piecewise Ring.inverse (fun _ => 0) := by
    funext x
    simp only [Set.piecewise]
    split
    · rfl
    · exact Ring.inverse_non_unit _ (by assumption)
  rw [he]
  exact hc.measurable_piecewise continuousOn_const hU

variable [NormedAlgebra ℂ F] [SecondCountableTopology F] {E Q : Ω → F}
  {R : Ω → ι → F} (z : ι → ℂ)

lemma observable_measurable (L : F →L[ℂ] ℂ) (A : Finset ι)
    (hR : ∀ v, Measurable fun ω => R ω v) :
    Measurable (fun ω => observable z L (R ω) A) := by
  have hp : ∀ l : List ι, Measurable fun ω => (l.map (R ω)).prod := by
    intro u
    induction u with
    | nil => exact measurable_const
    | cons v u ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (hR v).mul ih
  have hs : ∀ l : List (List ι), Measurable fun ω => (l.map (B z (R ω))).sum := by
    intro u
    induction u with
    | nil => exact measurable_const
    | cons v u ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (measurable_const.smul (hp v)).add ih
  exact measurable_const.mul (L.continuous.measurable.comp (hs A.toList.permutations'))

lemma conjugator_measurable (τ : F →L[ℂ] ℂ) (w p v : ℂ) (he : Measurable E)
    (hq : Measurable Q) :
    Measurable (fun ω => conjugator w p (τ (E ω * Q ω)) v (E ω) (Q ω)) := by
  unfold conjugator reverse forward imageLine numerator mass
  fun_prop

lemma moved_measurable [CompleteSpace F] (τ : F →L[ℂ] ℂ) (w h : ℂ) (t : ℝ) (v : ι)
    (he : Measurable E) (hq : Measurable Q) (hr : ∀ v, Measurable fun ω => R ω v) :
    Measurable (fun ω => moved z (R ω) w h t (τ (E ω * Q ω)) (E ω) (Q ω) v) := by
  have hd := conjugator_measurable τ w (point w h t) (z v) he hq
  exact (hd.mul (hr v)).mul (inverse_measurable.comp hd)

section Row
variable {M : α → Ω → F} {P : Ω → F} {t : α → ℝ}

theorem conjugator_in_measure (τ : F →L[ℂ] ℂ) {w v : ℂ}
    (hw : w ≠ conj w) (hv : v ≠ w) (hv' : v ≠ conj w)
    (ht : Tendsto t l (𝓝 0)) (ht' : ∀ᶠ a in l, t a ≠ 0)
    (he : TendstoInMeasure μ M l P) (hem : ∀ a, Measurable (M a)) (hq : Measurable Q)
    (hline : ∀ a, ∀ᵐ ω ∂μ, M a ω * M a ω = M a ω ∧
      M a ω * Q ω * M a ω = τ (M a ω * Q ω) • M a ω)
    (hc : ∀ᵐ ω ∂μ, τ (P ω * Q ω) ≠ 0) (h : ℂ) :
    TendstoInMeasure μ (fun a ω => (t a : ℂ)⁻¹ •
      (conjugator w (point w h (t a)) (τ (M a ω * Q ω)) v (M a ω) (Q ω) - 1)) l
      (fun ω => generator w h v (oblique (τ (P ω*Q ω)) (P ω) (Q ω))
        (-oblique (τ (P ω*Q ω)) (Q ω) (P ω))) := by
  apply transfer_measure he
  · intro a
    have hd := conjugator_measurable τ w (point w h (t a)) v (hem a) hq
    exact (measurable_const.smul (hd.sub measurable_const)).aestronglyMeasurable
  intro s hs
  filter_upwards [hc,ae_all_iff.mpr fun n => hline (s n)] with ω hc' he' hω
  have hm := τ.continuous.continuousAt.tendsto.comp (hω.mul_const (Q ω))
  exact conjugator_limit (ht.comp hs) (hs.eventually ht') hm hω (Eventually.of_forall he')
    hw hc' hv hv' h

/-- The conjugated trace observable acquires exactly one extra argument,
in either of its two complex orientations. This convergence takes place
before smearing in any of the parameters. -/
theorem moved_in_measure [CompleteSpace F] [DecidableEq ι] (τ : F →L[ℂ] ℂ)
    {A : Finset ι} {w u : ι}
    (ha : A.Nonempty) (hw : w ∉ A) (hu : u ∉ A)
    (hzw : Set.InjOn z (↑(insert w A) : Set ι))
    (hzu : Set.InjOn z (↑(insert u A) : Set ι))
    (hwu : z u = conj (z w)) (hn : z w ≠ conj (z w))
    (ht : Tendsto t l (𝓝 0)) (ht' : ∀ᶠ a in l, t a ≠ 0)
    (he : TendstoInMeasure μ M l P) (hem : ∀ a, Measurable (M a)) (hq : Measurable Q)
    (hr : ∀ v, Measurable fun ω => R ω v)
    (hline : ∀ a, ∀ᵐ ω ∂μ, M a ω * M a ω = M a ω ∧
      M a ω * Q ω * M a ω = τ (M a ω * Q ω) • M a ω)
    (hc : ∀ᵐ ω ∂μ, τ (P ω * Q ω) ≠ 0 ∧
      R ω w = oblique (τ (P ω*Q ω)) (P ω) (Q ω) ∧
      R ω u = -oblique (τ (P ω*Q ω)) (Q ω) (P ω))
    (L : F →L[ℂ] ℂ) (h : ℂ) :
    TendstoInMeasure μ (fun a ω => (Complex.I * (t a : ℂ))⁻¹ *
      (observable z L (moved z (R ω) (z w) h (t a) (τ (M a ω * Q ω)) (M a ω) (Q ω)) A -
        observable z L (R ω) A)) l
      (fun ω => h * observable z L (R ω) (insert w A) +
        conj h * observable z L (R ω) (insert u A)) := by
  apply transfer_measure he
  · intro a
    have hm := observable_measurable z L A (R := fun ω =>
      moved z (R ω) (z w) h (t a) (τ (M a ω * Q ω)) (M a ω) (Q ω))
      (fun v => moved_measurable z τ _ _ _ v (hem a) hq hr)
    exact (measurable_const.mul (hm.sub (observable_measurable z L A hr))).aestronglyMeasurable
  intro s hs
  filter_upwards [hc,ae_all_iff.mpr fun n => hline (s n)] with ω hc' he' hω
  have hm := τ.continuous.continuousAt.tendsto.comp (hω.mul_const (Q ω))
  exact moved_limit z ha hw hu hzw hzu hwu hn (ht.comp hs) (hs.eventually ht')
    hm hω (Eventually.of_forall he') hc'.1 hc'.2.1 hc'.2.2 L h

end Row

end Kpz.Profile.PhaseWord

import Kpz.Headline.TraceAnchorAccess
import Kpz.Headline.TraceFamily
import Kpz.Profile.JetSolution

/-!
# The global spatial phase estimate on the physical cut

At a chosen width the quantum dynamics controls the average discrepancy
from a spatial translation. A deterministic finite product transfers this
estimate to the limiting cut. Its error can be chosen at the scale of
the desired norm estimate, regardless of the number of factors required.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Anchor

open Kpz.Profile.Cut.JointRows

variable {C : Cutoff} {b e x δ K H M R : ℝ} {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ}

lemma change_norm {μ : Measure Ω} {f g i j : Ω → ℂ}
    (hc : Close μ f g δ) (hm : AEStronglyMeasurable (i-j) μ)
    (he : ∀ᵐ y ∂μ, ‖(f-g) y‖ = ‖(i-j) y‖) : Close μ i j δ := by
  refine ⟨hc.finite.congr_norm hm he,?_⟩
  rw [← toReal_eLpNorm,← eLpNorm_congr_norm_ae hc.finite.aestronglyMeasurable hm he,
    toReal_eLpNorm]
  exact hc.bound

lemma version_word (hf : Version D F G) (B : Board d) :
    word B F =ᵐ[D.ν] word B G := by
  filter_upwards [ae_all_iff.mpr (fun i => hf.agrees 0 ((B.s i).r,(B.s i).v)
    ⟨(B.s i).positive,B.widths i⟩)] with y hy
  unfold word signal
  simp_rw [hy]

lemma measurable_space (h : Model D F q) (x : ℝ) : Measurable (D.space x) := by
  have hphase : Continuous UniformColour.phase := by unfold UniformColour.phase; fun_prop
  exact hphase.measurable.comp (measurable_const.mul (h.measurable 0))

omit [IsMarkovKernel κ] in
lemma Access.version_of (ha : Access D F J) (hp : ∀ x, Measurable (D.space x))
    (hf : Version D F G) :
    Access D G J := by
  intro x hx δ hd
  obtain ⟨B,hb,ht⟩ := ha x hx δ hd
  refine ⟨B,change_norm hb ((word_measurable hf.measurable B).sub
    (hp x)).aestronglyMeasurable ?_,ht⟩
  filter_upwards [version_word hf B] with y hy
  rw [Pi.sub_apply,Pi.sub_apply,hy]

omit [IsMarkovKernel κ] in
lemma Access.version (ha : Access D F J) (h : Model D F q) (hf : Version D F G) :
    Access D G J := ha.version_of (measurable_space h) hf

set_option maxHeartbeats 1200000 in
theorem Tested.compare (B : Board d) (ht : Tested J B x δ) [SFinite D.ν]
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1) (hi : Isometry D F Q)
    (hv : ∀ᶠ N : ℝ in atTop, ∃ w : Cell.Window C d b e N,
      J.VectorBound C (w.distribution Q zero_lt_one (le_refl (16*d*b)) x 0) H) :
    Close D.ν (oscillation C F e x 0) (word B F) (√(2*(4*H+2*δ^2))) := by
  obtain ⟨_,w,_⟩ := hv.exists
  obtain ⟨hf,hb⟩ := ht.bound hm hu hi w hv
  obtain ⟨ha,hc⟩ := mean_bound hm hu hi (strip hm hu w x 0) (reading_measurable hm w.positive C x 0)
    B ((quantum_limit J hm hu hi w x B).mono fun _ hs => hs.1) hf
  exact ⟨ha,Real.le_sqrt_of_sq_le (hc.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))⟩

def spaceFactor (H : ℝ) := √(2*(4*H+2))+1/2

lemma combine (hH : 0 ≤ H) (he : 0 < e) :
    √(2*(4*(H*e^(1/3:ℝ))+2*(e^(1/6:ℝ))^2)) + e^(1/6:ℝ)/2 =
      spaceFactor H * e^(1/6:ℝ) := by
  have hd : e^(1/3:ℝ) = (e^(1/6:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast he.le]
    norm_num
  rw [hd,show 2*(4*(H*(e^(1/6:ℝ))^2)+2*(e^(1/6:ℝ))^2) =
    2*(4*H+2)*(e^(1/6:ℝ))^2 by ring,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  unfold spaceFactor
  ring

variable {J₀ : JointRows hS q (normalizedProbe q) κ}

lemma Access.continuation (ha : Access D F J₀) (A : J₀.Continuation) :
    Access D F A.realRows := by
  intro x hx δ hd
  obtain ⟨B,hB,ht⟩ := ha x hx δ hd
  refine ⟨B,hB,?_⟩
  intro R
  obtain ⟨N,hn,hi,hb⟩ := ht (max R 1)
  have hp : 0 < N := zero_lt_one.trans_le ((le_max_right _ _).trans hn)
  have he : ∀ᵐ y ∂momentumMeasure ⊗ₘ chartKernel κ N,
      word B (modes A.realRows N) y = word B (modes J₀ N) y := by
    change ∀ᵐ y ∂momentumMeasure ⊗ₘ chartKernel κ N,
      word B (rows A.realRows N) (liftChart N y) = word B (rows J₀ N) (liftChart N y)
    refine ae_of_ae_map (liftChart_measurable N).aemeasurable
      (p := fun p => word B (rows A.realRows N) p = word B (rows J₀ N) p) ?_
    rw [transported κ hp]
    apply Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    have hag (i : Fin B.count) : ∀ᵐ p ∂Kpz.Transport.brillouin ⊗ₘ κ,
        rows A.realRows N p 0 ((B.s i).r,(B.s i).v) = rows J₀ N p 0 ((B.s i).r,(B.s i).v) :=
      A.agree _ _
    filter_upwards [ae_all_iff.mpr hag] with p hp'
    unfold word signal
    simp_rw [hp']
  have he' : waveGap A.realRows B x N =ᵐ[momentumMeasure ⊗ₘ chartKernel κ N]
      waveGap J₀ B x N := he.mono fun y hy => by unfold waveGap; rw [hy]
  exact ⟨N,(le_max_left _ _).trans hn,hi.congr he'.symm,(integral_congr_ae he').trans_le hb⟩

private lemma Access.positive_of [SFinite D.ν] (ha : Access D G J₀)
    (hi : Isometry D G (normalizedProbe q))
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => G z.1 i z.2))
    (hu : ∀ y i z, ‖G y i z‖ = 1)
    (hv : J₀.VectorApproximation C b M R H) (hH : 0 ≤ H)
    (he : 0 < e) (he' : e < 1/4) (hx : 0 ≤ x) (hx' : |x| ≤ M*e^(-(1/32:ℝ))) :
    Close D.ν (oscillation C G e x 0) (D.space x) (spaceFactor H * e^(1/6:ℝ)) := by
  obtain ⟨B,hB,ht⟩ := ha x hx (e^(1/6:ℝ)) (by positivity)
  rw [←combine hH he]
  refine (ht.compare (b := b) B hm hu hi ?_).trans hB
  filter_upwards [eventually_ge_atTop (e^(-R))] with N hn
  exact hv e he he' N hn x 0 hx' (by rw [abs_zero]; exact (abs_nonneg x).trans hx')

lemma Access.space_of [SFinite D.ν] (ha : Access D G J₀)
    (hi : Isometry D G (normalizedProbe q))
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => G z.1 i z.2))
    (hu : ∀ y i z, ‖G y i z‖ = 1) (hp : ∀ x, Measurable (D.space x))
    (hv : J₀.VectorApproximation C b M R H) (hH : 0 ≤ H)
    (he : 0 < e) (he' : e < 1/4) (hx : |x| ≤ M*e^(-(1/32:ℝ))) :
    Close D.ν (oscillation C G e x 0) (D.space x) (spaceFactor H * e^(1/6:ℝ)) := by
  rcases le_total 0 x with hx' | hx'
  · exact ha.positive_of hi hm hu hv hH he he' hx' hx
  have hc := ha.positive_of hi hm hu hv hH he he' (neg_nonneg.mpr hx') (by rwa [abs_neg])
  refine change_norm hc ((oscillation_measurable hm he C x 0).sub
    (hp x)).aestronglyMeasurable (.of_forall fun y => ?_)
  have hr : reading C G e (-x) 0 = -reading C G e x 0 := by simpa using reading_neg C G e x 0
  have hn (u : ℝ) : UniformColour.phase (-u) = conj (UniformColour.phase u) := by
    simp [UniformColour.phase,←Complex.exp_conj]
  simp only [Pi.sub_apply,oscillation,Function.comp_apply,Cut.space,hr,Pi.neg_apply,neg_mul,hn,
    ←map_sub,Complex.norm_conj]

lemma Access.positive (ha : Access D F J₀) (h : Model D F q) (hf : Version D F G)
    (hv : J₀.VectorApproximation C b M R H) (hH : 0 ≤ H)
    (he : 0 < e) (he' : e < 1/4) (hx : 0 ≤ x) (hx' : |x| ≤ M*e^(-(1/32:ℝ))) :
    Close D.ν (oscillation C G e x 0) (D.space x) (spaceFactor H * e^(1/6:ℝ)) := by
  let := h.finite
  exact (ha.version h hf).positive_of (hf.isometry h.isometry) hf.measurable hf.unit
    hv hH he he' hx hx'

lemma Access.space (ha : Access D F J₀) (h : Model D F q) (hf : Version D F G)
    (hv : J₀.VectorApproximation C b M R H) (hH : 0 ≤ H)
    (he : 0 < e) (he' : e < 1/4) (hx : |x| ≤ M*e^(-(1/32:ℝ))) :
    Close D.ν (oscillation C G e x 0) (D.space x) (spaceFactor H * e^(1/6:ℝ)) := by
  let := h.finite
  exact (ha.version h hf).space_of (hf.isometry h.isometry) hf.measurable hf.unit
    (measurable_space h) hv hH he he' hx

end Anchor

open Anchor Angular.RankOne

def SpatialEstimate (D : Cut Ω) (G : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (C : Cutoff) : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∃ K : ℝ, 0 ≤ K ∧
    ∀ e : ℝ, 0 < e → e < 1/4 → ∀ x : ℝ, |x| ≤ M*e^(-(1/32:ℝ)) →
      Close D.ν (oscillation C G e x 0) (D.space x) (K*e^(1/6:ℝ))

theorem Family.spatial_estimate (A : Family) (hd : 2 ≤ d)
    {G : PhysicalSpace d → Fin (d-1) → ℝ × ℝ → ℂ}
    (hf : Version (A.D d) (observed d) G) (C : Cutoff) :
    SpatialEstimate (A.D d) G C := by
  have h := A.model d hd
  obtain ⟨S,hS,hP,κ,hκ,J,hJ,P,hν,hp⟩ := A.realized d hd
  have ha := (access P h hν hp).continuation (J.continuation h.hermitian h.traceless)
  have hr := (J.continuation h.hermitian h.traceless).harmonic hJ hP h.traceless
  obtain ⟨B,hb⟩ := uniform_bounds C (NeZero.one_le : 1 ≤ d)
  obtain ⟨R,_,hM⟩ := (hr.derivative hd h.hermitian h.traceless h.nonzero C).vectors
    hb h.hermitian h.traceless h.nonzero
  intro M hm
  obtain ⟨H,hH,hv⟩ := hM M hm
  exact ⟨spaceFactor H,by unfold spaceFactor; positivity,
    fun _ he hu _ hx => ha.space h hf hv hH.le he hu hx⟩

end Kpz.Headline.Static


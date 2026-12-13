import Kpz.Headline.TraceAnchorSpatial

/-!
# Spatial estimates for the mean of a Poisson list

The comparison with a fixed word controls the whole Poisson mean.
It is useful here to keep its real attenuation, since independent
lists then multiply under expectation.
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

open Kpz.Profile.Cut.JointRows

variable {C : Cutoff} {b e x t δ K H M R : ℝ} {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ}

def Measurement.mean (h : Measurement u F A P T) (y : Ω) :=
  ∫ s, sampleProduct (h.G y) s ∂sampleLaw u.ρ.mass u.ρ.normalize

omit [NeZero d] [NeZero (d-1)] in
lemma Measurement.mean_measurable (h : Measurement u F A P T) : Measurable h.mean :=
  (joint_sampleProduct h.joint).stronglyMeasurable.integral_prod_left'.measurable

omit [NeZero d] [NeZero (d-1)] in
lemma Measurement.mean_bound (h : Measurement u F A P T) (y : Ω) : ‖h.mean y‖ ≤ 1 :=
  (norm_integral_le_of_norm_le (integrable_const (1:ℝ))
    (.of_forall fun s => (norm_sampleProduct (h.unit y) s).le)).trans_eq (by simp)

omit [NeZero d] [NeZero (d-1)] in
theorem Measurement.mean_both {v : SignedLaw X} {U V W : Ω → ℝ}
    (h : Measurement u F A P T) (g : Measurement v F U V W) :
    (h.both g).mean = h.mean*g.mean := by
  funext y
  rw [Pi.mul_apply,mean,mean,mean,(h.both g).exponent,h.exponent,g.exponent,←Complex.exp_add]
  simp only [Pi.add_apply,Complex.ofReal_add]
  congr 1
  ring

namespace Anchor

lemma mean_cost [SFinite D.ν]
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (h : Measurement u F A P T) (B : Board d)
    (hf : ∀ᵐ s ∂sampleLaw u.ρ.mass u.ρ.normalize,
      Integrable (fun y => ‖sampleProduct (h.G y) s-word B F y‖^2) D.ν)
    (hg : Integrable (cost D.ν F h B) (sampleLaw u.ρ.mass u.ρ.normalize)) :
    MemLp (h.mean-word B F) 2 D.ν ∧
    lpNorm (h.mean-word B F) 2 D.ν ^ 2 ≤
      ∫ s, cost D.ν F h B s ∂sampleLaw u.ρ.mass u.ρ.normalize := by
  suffices MemLp (h.mean-word B F) 2 D.ν ∧ lpNorm (h.mean-word B F) 2 D.ν ^ 2 ≤
      1*(∫ s, cost D.ν F h B s ∂sampleLaw u.ρ.mass u.ρ.normalize) by simpa using this
  refine cost_control hm h B hf hg h.mean_measurable ?_
  intro y
  have hm' : Measurable (h.G y) := h.joint.comp measurable_prodMk_left
  simpa only [Measurement.mean,one_mul,norm_sub_rev (word B F y)] using
    average_distance (measurable_sampleProduct hm') (norm_sampleProduct (h.unit y))
      (sampleLaw u.ρ.mass u.ρ.normalize) (word B F y)

variable {J₀ : JointRows hS q (normalizedProbe q) κ}

set_option maxHeartbeats 1200000 in
theorem Access.mean_positive (ha : Access D F J₀) (h : Model D F q) (hf : Version D F G)
    (hv : J₀.VectorApproximation C b M R H) (hH : 0 ≤ H)
    {N : ℝ} (w : Cell.Window C d b e N)
    (hx : 0 ≤ x) (hx' : |x| ≤ M*e^(-(1/32:ℝ))) :
    Close D.ν (strip hf.measurable hf.unit w x 0).mean (D.space x)
      (spaceFactor H * e^(1/6:ℝ)) := by
  let := h.finite
  have he := w.positive
  obtain ⟨B,hB,ht⟩ := ha.version h hf x hx (e^(1/6:ℝ)) (by positivity)
  rw [←combine hH he]
  have hi := hf.isometry h.isometry
  have ht' : ∀ᶠ N : ℝ in atTop, ∃ w : Cell.Window C d b e N,
      J₀.VectorBound C (w.distribution (normalizedProbe q) zero_lt_one (le_refl (16*d*b)) x 0)
        (H*e^(1/3:ℝ)) := by
    filter_upwards [eventually_ge_atTop (e^(-R))] with N hn
    exact hv e he w.small N hn x 0 hx' (by rw [abs_zero]; exact (abs_nonneg x).trans hx')
  obtain ⟨h₁,h₂⟩ := ht.bound hf.measurable hf.unit hi w ht'
  obtain ⟨h₃,h₄⟩ := mean_cost hf.measurable (strip hf.measurable hf.unit w x 0) B
    ((quantum_limit J₀ hf.measurable hf.unit hi w x B).mono fun _ hs => hs.1) h₁
  refine Close.trans ⟨h₃, Real.le_sqrt_of_sq_le ((h₄.trans h₂).trans ?_)⟩ hB
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

omit [MeasurableSpace Ω] [NeZero d] [NeZero (d-1)] in
lemma conjugate (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (C : Cutoff) (e x t : ℝ) :
    chargeLoss C F e (-x) (-t) = chargeLoss C F e x t := by
  unfold chargeLoss Clock.Data.damping attenuation
  simp only [neg_neg,neg_mul,←neg_add,abs_neg]

theorem Access.mean (ha : Access D F J₀) (h : Model D F q) (hf : Version D F G)
    (hv : J₀.VectorApproximation C b M R H) (hH : 0 ≤ H)
    {N : ℝ} (w : Cell.Window C d b e N)
    (hx : |x| ≤ M*e^(-(1/32:ℝ))) :
    Close D.ν (strip hf.measurable hf.unit w x 0).mean (D.space x)
      (spaceFactor H * e^(1/6:ℝ)) := by
  rcases le_total 0 x with hx'|hx'
  · exact ha.mean_positive h hf hv hH w hx' hx
  let V := fun u => strip hf.measurable hf.unit w u 0
  have hc := ha.mean_positive h hf hv hH w (neg_nonneg.mpr hx') (by rwa [abs_neg])
  refine change_norm hc ((V x).mean_measurable.sub
    (measurable_space h x)).aestronglyMeasurable (.of_forall fun y => ?_)
  have hr : reading C G e (-x) 0 = -reading C G e x 0 := by simpa using reading_neg C G e x 0
  have hs : chargeLoss C G e (-x) 0 = chargeLoss C G e x 0 := by simpa using conjugate G C e x 0
  have hm : (V (-x)).mean y = conj ((V x).mean y) := by
    rw [Measurement.mean,Measurement.mean,(V (-x)).exponent,(V x).exponent,← Complex.exp_conj]
    simp [hs,hr]
  have hn (u : ℝ) : UniformColour.phase (-u) = conj (UniformColour.phase u) := by
    simp [UniformColour.phase,←Complex.exp_conj]
  change ‖(V (-x)).mean y-D.space (-x) y‖ = ‖(V x).mean y-D.space x y‖
  rw [hm,Cut.space,Cut.space,neg_mul,hn,← map_sub,Complex.norm_conj]

end Anchor
end Kpz.Headline.Static

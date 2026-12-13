import Kpz.Profile.WaveAverage
import Kpz.Profile.WaveComposition
import Kpz.Profile.WaveCoupling

/-!
# A common local charge vector from finite Poisson products

For a fixed scale we sample a list of rows once, independently of the
momentum. The joint spectral law identifies each exact product. The
response at the rapidity cutoff is the Poisson average of these products.
Projecting successively and averaging over lists of bounded total radius
gives a local approximation whose radius uses only the three logarithms
from the mean buffer length.
-/
noncomputable section
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal InnerProductSpace
namespace Kpz.Profile

open Kpz.Fibre Kpz.Setting Kpz.Rows Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {T : X → Hs d →L[ℂ] Hs d} {F : Ω → X → ℂ} {b : X → ℕ}
variable {C N k α : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ν : Measure X} [IsProbabilityMeasure ν] {r : ℝ≥0}

/-- The imaginary phase after cutting off the rapidities. -/
def poissonPhase (r : ℝ≥0) (ν : Measure X) (f : X → ℂ) := (r:ℝ)*(∫ u, f u ∂ν).im

def spectralOverlap (μ : Measure Ω) (F : Ω → X → ℂ) (s : Sample X) : ℝ :=
  ∫ z, (sampleProduct (F z) s).re ∂μ

omit [MeasurableSpace X] in
lemma spectralOverlap_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hu : ∀ z x, ‖F z x‖ = 1) (s : Sample X) :
    |spectralOverlap μ F s| ≤ 1 := by
  rw [spectralOverlap,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (1:ℝ)) ?_).trans_eq (by simp)
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans_eq (norm_sampleProduct (hu z) s)

theorem spectralOverlap_mean (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : Measurable (Function.uncurry F))
    (hu : ∀ z x, ‖F z x‖ = 1) :
    Integrable (spectralOverlap μ F) (sampleLaw r ν) ∧
    (∫ s, spectralOverlap μ F s ∂sampleLaw r ν) =
      ∫ z, exp (-poissonLoss r ν (F z))*cos (poissonPhase r ν (F z)) ∂μ := by
  let g := fun p : Sample X × Ω => (sampleProduct (F p.2) p.1).re
  have hi : Integrable g ((sampleLaw r ν).prod μ) := by
    refine (integrable_const (1:ℝ)).mono' (joint_sampleProduct hm).re.aestronglyMeasurable
      (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans_eq (norm_sampleProduct (hu p.2) p.1)
  refine ⟨hi.integral_prod_left,?_⟩
  have h := (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
  apply h.trans
  refine integral_congr_ae (.of_forall fun z => ?_)
  exact poisson_product_real r ν (hm.comp measurable_prodMk_left) (hu z)

/-- A representation of the exact products and one-particle estimates
in the same conditional spectral state near zero momentum. -/
structure LocalSpectrum (q : Matrix (Fin d) (Fin d) ℂ) (T : X → Hs d →L[ℂ] Hs d)
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] (α C N k : ℝ)
    (μ : Measure Ω) (F : Ω → X → ℂ) : Prop where
  measurable : Measurable (Function.uncurry F)
  unit : ∀ z x, ‖F z x‖ = 1
  products : ∀ᵐ s ∂sampleLaw r ν, spectralOverlap μ F s =
    (⟪fibK k (ev q),fibrePrefix q T k s.1 s.2⟫_ℂ).re
  moments : ∃ w a u : Ω → ℝ, TruncationBounds q α C N k μ w a u
      (fun z => poissonPhase r ν (F z)) (fun z => poissonLoss r ν (F z))

theorem LocalSpectrum.charge_error (h : LocalSpectrum q T r ν α C N k μ F)
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (hC : 0 < C) (ha : 0 < α)
    (hn : 1 ≤ N) (hl : 1 ≤ log (2*N)) :
    |chargeCos q k (N^3) - ∫ s, spectralOverlap μ F s ∂sampleLaw r ν| ≤
      6*C*log (2*N)^7 * Dk k^2 * N^(4-α) + 3*C*N^(-120:ℝ) := by
  obtain ⟨w,a,u,hb⟩ := h.moments
  have hm : Measurable (fun z => ∫ t, F z t ∂ν) :=
    h.measurable.stronglyMeasurable.integral_prod_right'.measurable
  rw [(spectralOverlap_mean r ν μ h.measurable h.unit).2]
  exact hb.cosine_error hH h0 htr hC ha hn hl
    (measurable_const.mul hm.im) (measurable_const.mul (measurable_const.sub hm.re))
    (fun z => poissonLoss_nonneg r ν (h.unit z))

/-- Finite-scale inputs for the local approximation. The spectral state
is only needed in the shrinking interval around zero momentum. -/
structure LocalProductData (X Ω : Type*) [MeasurableSpace X] [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] (q : Matrix (Fin d) (Fin d) ℂ) (α C N : ℝ) where
  r : ℝ≥0
  ν : ProbabilityMeasure X
  T : X → Hs d →L[ℂ] Hs d
  b : X → ℕ
  rows : BufferedRows T b C N
  single : ∀ x, (b x:ℝ) ≤ singleBuffer C α N
  total : (r:ℝ) * (∫ x, (b x : ℝ) ∂(ν : Measure X)) ≤ meanBuffer C α N
  spectral : ∀ᵐ k : ℝ, |k| ≤ N^(-2+1/10:ℝ) → ∃ (μ : ProbabilityMeasure Ω) (F : Ω → X → ℂ),
    LocalSpectrum q T r ν α C N k μ F

def LocalProducts (X Ω : Type*) [MeasurableSpace X] [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] (q : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1/100 → ∃ C : ℝ, 1 ≤ C ∧
    ∀ᶠ N : ℝ in atTop, Nonempty (LocalProductData X Ω q α C N)

private lemma measurable_at {Z : Type*} [MeasurableSpace Z] {f : ℝ → Z → ℝ}
    (h : Measurable (Function.uncurry f)) (k : ℝ) : Measurable (f k) :=
  h.comp measurable_prodMk_left

lemma BufferedRows.integrable_product (h : BufferedRows T b C N)
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (hc : 0 < C)
    (k : ℝ) (μ : Measure (Sample X)) [IsProbabilityMeasure μ] :
    Integrable (Cut.productAmplitude q T k) μ ∧
    ∀ᵐ s ∂μ, ‖Cut.productAmplitude q T k s‖ ≤ 1 := by
  have hv : ∀ x k, Fibred k (T x) := by
    intro x k
    obtain ⟨L,hL,hT,_⟩ := h.decay x
    exact hT.fibred hc hL k
  have hct : ∀ x, ‖T x‖ ≤ 1 := by
    intro x
    obtain ⟨L,_,hT,_⟩ := h.decay x
    exact hT.contraction
  let g := Cut.productAmplitude q T k
  have hmg : Measurable g :=
    measurable_at (f := Cut.productAmplitude q T)
      (Cut.productAmplitude_measurable htr h.measurable hv) k
  have hbg : ∀ᵐ s ∂μ, ‖g s‖ ≤ 1 :=
    .of_forall fun s => by
      rw [Real.norm_eq_abs]
      exact Cut.productAmplitude_bound hH h0 htr hct k s
  have hi : Integrable g μ :=
    (integrable_const (1:ℝ)).mono' hmg.aestronglyMeasurable hbg
  exact ⟨hi,hbg⟩
  
set_option maxHeartbeats 550000 in
theorem LocalProducts.compactApproximation (h : LocalProducts X Ω q)
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) : CompactApproximation q := by
  intro α ha ha'
  obtain ⟨C,hC,hd⟩ := h α ha ha'
  have hc := zero_lt_one.trans_le hC
  refine ⟨6*C,by positivity,?_⟩
  filter_upwards [hd,buffer_budget ha ha' hC,eventually_ge_atTop (18*C),
    eventually_ge_atTop (exp 1),eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<120)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with N hN hb hn hl hn' hs
  obtain ⟨w⟩ := hN
  obtain ⟨hp,ht,n,hn₁,hn₂,hn₃,hn₄⟩ := hb
  have hN' := zero_lt_one.trans_le hn'
  have hlog : 1 ≤ log (2*N) := (le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have htail := (buffer_tail w.rows.length hp w.single w.total hn₂).trans ht
  obtain ⟨Y,hY,he⟩ := w.rows.average hH h0 htr hc hn' hlog hn hn₄ htail
  have hlen : (n:ℝ) ≤ 6*C*log (2*N)^3*N^(2+α) := by
    apply hn₃.trans
    unfold meanBuffer
    have := zero_lt_one.trans_le hlog
    linarith only [show 0 ≤ C*log (2*N)^3*N^(2+α) by positivity]
  refine ⟨n,Y,hn₁,hlen,hY,?_⟩
  rw [← Filter.eventually_and]
  filter_upwards [w.spectral] with k hk
  let g := Cut.productAmplitude q w.T k
  obtain ⟨hi,hbg⟩ := w.rows.integrable_product hH h0 htr hc k (sampleLaw w.r w.ν)
  have hm := he k g hi (by simpa only [Real.norm_eq_abs] using hbg) (.of_forall fun _ => rfl)
  constructor
  · have hm' : |∫ s, g s ∂sampleLaw w.r w.ν| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le (integrable_const (1:ℝ)) hbg).trans_eq (by simp)
    rw [abs_le] at hm hm' ⊢
    constructor <;> linarith only [hm,hm',hs]
  · intro hu
    obtain ⟨μ,F,hF⟩ := hk hu
    have hf := hF.charge_error hH h0 htr hc ha hn' hlog
    have hg : (∫ s, spectralOverlap μ F s ∂sampleLaw w.r w.ν) =
        ∫ s, g s ∂sampleLaw w.r w.ν := integral_congr_ae hF.products
    rw [hg] at hf
    apply (abs_sub_le _ _ _).trans
    apply (add_le_add hf hm).trans
    have ht : (3*C+2)*N^(-120:ℝ) ≤ 6*C*N^(-100:ℝ) := by
      gcongr <;> linarith
    linarith only [ht]

end Kpz.Profile

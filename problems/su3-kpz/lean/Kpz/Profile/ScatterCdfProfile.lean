import Kpz.Profile.ScatterCdfCentre

/-!
# Local averages and all intervals from spatial Fourier decay

The bounds below require only a single power bound at large
positive spatial frequencies. A separate statement gives the interval
estimate in terms of the concentration of the frequency law, with no
decay hypothesis.
-/

noncomputable section
open Matrix Real MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Kpz.Profile
open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum Step

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ} {δ : ℝ}

theorem Step.Convergence.positive_neighbourhood (hδ : Convergence q (profile μ) δ)
    (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (hF : IntegrableOn (frequencyResponse G) (Ioi 0)) :
    ∃ R c T : ℝ, 0 < R ∧ 0 < c ∧ 0 < T ∧ ∀ t : ℝ, T ≤ |t| → ∀ x : ℝ, |x| ≤ R →
      c ≤ localAverage q t (aperture (δ/8) t) x := by
  obtain ⟨C,hC,he⟩ := hδ.spatial_rate H hd hq h₀ ht hμ hF
  obtain ⟨hz,hp⟩ := density_centre H hd hq h₀ ht hμ hF
  have hi := Cosine.integrable_of_weighted H.response_continuous ((Cosine.weighted_iff G).mpr hF)
  have hc : ContinuousAt (Cosine.density (response G)) 0 := (Cosine.density_continuous hi).continuousAt
  obtain ⟨R,hR,hr⟩ := Metric.continuousAt_iff.mp hc (centreValue μ/4) (by positivity)
  have hd' := hδ.pos
  have hu := (tendsto_rpow_neg_atTop (show 0 < δ/16 by positivity)).const_mul C
  rw [mul_zero] at hu
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((hu.eventually (gt_mem_nhds (show 0 < centreValue μ/4 by positivity))).and
      (eventually_ge_atTop (1:ℝ)))
  refine ⟨R/2,centreValue μ/2,max T 1,by positivity,by positivity,by positivity,?_⟩
  intro t ht' x hx
  have ht'' : 0 < |t| := zero_lt_one.trans_le (max_le_iff.mp ht').2
  have hy := hr (x := x) (by rw [Real.dist_eq,sub_zero];linarith)
  rw [Real.dist_eq,hz] at hy
  have hy' := (hT |t| (max_le_iff.mp ht').1).1
  linarith only [(abs_lt.mp hy).1,(abs_le.mp (he t (abs_pos.mp ht'') x)).1,hy']

/-- Uniform comparison for all intervals. The first assertion gives a
rate at any resolution even when the law has atoms. If the large
spatial frequencies decay, both the frequency cdf and shrinking
spatial windows admit power errors with no concentration term. -/
theorem exchange_interval_profile (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) :
    ∃ (G : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) (δ : ℝ),
      StrongLimit q G ∧ FrequencyLaw G μ ∧ Convergence q (profile μ) δ ∧ 0 < δ ∧
      (∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, k ≠ 0 → ∀ h κ : ℝ, 0 < h → 0 ≤ κ →
        (∀ x, (μ : Measure ℝ).real (Icc x (x+h)) ≤ κ) → ∀ s : Set ℝ, OrdConnected s →
        |(rescaledFrequency hq h₀ ht k : Measure ℝ).real s - (μ : Measure ℝ).real s| ≤
          2*(C*|k|^η/h+κ)) ∧
      ((∃ B : ℝ, ∀ p : ℝ, 1 ≤ p → |response G p| ≤ B*p^(-7/4:ℝ)) →
        let f := Cosine.density (response G)
        let ρ := Cosine.density (frequencyResponse G)
        Continuous f ∧ Function.Even f ∧ (∀ x, |f x| ≤ Cosine.bound (response G)) ∧
        (∀ x y, |f x-f y| ≤ Cosine.halfBound (response G)*√|x-y|) ∧
        Continuous ρ ∧ Function.Even ρ ∧ (∀ x, 0 ≤ ρ x ∧ ρ x ≤ Cosine.bound (frequencyResponse G)) ∧
        (μ : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
        (∀ p : ℝ, -1 < p → p < 0 → Integrable (fun x => |x|^p) (μ : Measure ℝ)) ∧
        f 0 = centreValue μ ∧ 0 < centreValue μ ∧
        (∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, k ≠ 0 → ∀ s : Set ℝ, OrdConnected s →
          |(rescaledFrequency hq h₀ ht k : Measure ℝ).real s - ∫ x in s, ρ x| ≤ C*|k|^η) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ≠ 0 → ∀ x : ℝ,
          |localAverage q t (aperture (δ/8) t) x - f x| ≤ C*|t|^(-(δ/16))) ∧
        (∃ R c T : ℝ, 0 < R ∧ 0 < c ∧ 0 < T ∧ ∀ t : ℝ, T ≤ |t| →
          ∀ x : ℝ, |x| ≤ R → c ≤ localAverage q t (aperture (δ/8) t) x)) := by
  obtain ⟨G,μ,δ,H,hμ,_,hδ,_⟩ := exchange_step hd hq h₀ ht
  refine ⟨G,μ,δ,H,hμ,hδ,hδ.pos,H.frequency_interval_rate hd hq h₀ ht hμ,?_⟩
  rintro ⟨B,hB⟩ f ρ
  have hw := Cosine.weighted_decay H.response_continuous hB
  have hF := (Cosine.weighted_iff G).mp hw
  have hi := Cosine.integrable_of_weighted H.response_continuous hw
  obtain ⟨hρ,hs,hp,_,hl,_,he⟩ := H.frequency_density hd hq h₀ ht hμ hF
  obtain ⟨hz,hv⟩ := density_centre H hd hq h₀ ht hμ hF
  refine ⟨Cosine.density_continuous hi,Cosine.density_even _,Cosine.density_bound hi,
    Cosine.density_half hi hw,hρ,hs,hp,hl,fun _ => H.frequency_negative_moment hd hq h₀ ht hμ hF,
    hz,hv,?_,hδ.spatial_rate H hd hq h₀ ht hμ hF,hδ.positive_neighbourhood H hd hq h₀ ht hμ hF⟩
  obtain ⟨C,η,hC,hη,hr⟩ := H.frequency_cdf hd hq h₀ ht hμ hF
  refine ⟨C,η,hC,hη,?_⟩
  intro k hk s hs
  rw [show (∫ x in s, ρ x) = (μ : Measure ℝ).real s from (he s hs.measurableSet).symm]
  exact hr k hk s hs

end Kpz.Profile

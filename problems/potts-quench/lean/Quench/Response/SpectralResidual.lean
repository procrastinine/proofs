module

public import Quench.Response.OddSpectrum

/-!
# The only possible excess over a positive-energy spectrum

When the target has strictly positive energy, equality of commutators
forces every cluster measure to contain the target. No restriction on
the negative frequencies of the cluster measure is needed. Saturation
of a single positive reading eliminates any excess.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace Quench

variable {μ σ ρ : Measure Lab} {w f : Lab → ℝ}

theorem SameWindows.residual (h : SameWindows μ σ) (hi : Integrable windowWeight μ)
    (hj : Integrable windowWeight σ) (hs : ∀ᵐ q ∂σ, 0 < q.2) :
    ∃ ρ : Measure Lab, μ = σ + ρ := by
  have ha : (σ.map Neg.neg).restrict upward = 0 := by
    rw [Measure.restrict_eq_zero,Measure.map_apply measurable_neg upward_measurable]
    have hz : ∀ᵐ q ∂σ, 0 ≤ q.2 := hs.mono fun _ hq => hq.le
    rw [ae_iff] at hz
    simpa [upward,preimage,not_le] using hz
  have hb : σ.restrict upward = σ := Measure.restrict_eq_self_of_ae_mem hs
  have he := congrArg (fun ν : Measure Lab => ν.restrict upward) (h.odd hi hj)
  simp only [Measure.restrict_add,ha,hb,add_zero] at he
  refine ⟨(μ.map Neg.neg).restrict upward + μ.restrict upwardᶜ, ?_⟩
  rw [← add_assoc,← he,Measure.restrict_add_restrict_compl upward_measurable]

variable {ι : Type*} {l l' : Filter ι} {ν : ι → Measure Lab} {N : ι → ℝ}
  {x γ A B b c V : ℝ}

/-- An upper estimate suffices. The opposite bound follows by testing
against compactly supported truncations. -/
def ReadingUpper (ν : ι → Measure Lab) (l : Filter ι) (f : Lab → ℝ) (σ : Measure Lab) : Prop :=
  ∀ t : ℝ, (∫ q, f q ∂σ) < t → ∀ᶠ i in l, (∫ q, f q ∂ν i) < t

theorem ReadingUpper.of_tendsto (h : Tendsto (fun i => ∫ q, f q ∂ν i) l
    (𝓝 (∫ q, f q ∂σ))) : ReadingUpper ν l f σ := fun _ ht => h.eventually (gt_mem_nhds ht)

theorem ReadingUpper.mono (h : ReadingUpper ν l f σ) (hl : l' ≤ l) :
    ReadingUpper ν l' f σ := fun _ ht => (h _ ht).filter_mono hl

theorem CompactLimit.no_excess [l.NeBot] [IsFiniteMeasureOnCompacts ρ]
    (h : CompactLimit ν l (σ + ρ)) (hf : PositiveWeight f) (hi : ∀ i, Integrable f (ν i))
    (hs : Integrable f σ) (hu : ReadingUpper ν l f σ) : ρ = 0 := by
  let G (n : ℕ) (q : Lab) := compactCut n q * f q
  have hc (n : ℕ) : Continuous (G n) := (compactCut_continuous n).mul hf.continuous
  have hk (n : ℕ) : HasCompactSupport (G n) := (compactCut_compact n).mul_right
  have hp (n : ℕ) (q : Lab) : 0 ≤ G n q := mul_nonneg (compactCut_bounds _ _).1 (hf.pos _).le
  have hj {τ : Measure Lab} (ht : Integrable f τ) (n : ℕ) : Integrable (G n) τ :=
    ht.mono' (hc n).aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (hp n q)]
      exact mul_le_of_le_one_left (hf.pos _).le (compactCut_bounds _ _).2)
  have hr (n : ℕ) : Integrable (G n) ρ := (hc n).integrable_of_hasCompactSupport (hk n)
  have bound (n : ℕ) :
      (∫ q, G n q ∂σ) + (∫ q, G n q ∂ρ) ≤ ∫ q, f q ∂σ := by
    rw [← integral_add_measure (hj hs n) (hr n)]
    by_contra! hn
    obtain ⟨r,hr₁,hr₂⟩ := exists_between hn
    obtain ⟨i,hi₁,hi₂⟩ := ((hu r hr₁).and
      ((h _ (hc n) (hk n)).eventually (lt_mem_nhds hr₂))).exists
    exact (not_le.mpr (lt_trans hi₁ hi₂)) (integral_mono (hj (hi i) n) (hi i)
      fun q => mul_le_of_le_one_left (hf.pos _).le (compactCut_bounds _ _).2)
  have hz (n : ℕ) : G n =ᵐ[ρ] 0 := by
    have he : (∫ q, f q ∂σ) + (∫ q, G n q ∂ρ) ≤ ∫ q, f q ∂σ := by
      refine le_of_tendsto ((compactCut_limit hs).add_const _) ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      refine le_trans (add_le_add le_rfl (integral_mono (hr n) (hr m) ?_)) (bound m)
      intro q
      apply mul_le_mul_of_nonneg_right _ (hf.pos _).le
      unfold compactCut
      gcongr
    exact (integral_eq_zero_iff_of_nonneg (fun q => hp n q) (hr n)).mp
      (le_antisymm (by linarith) (integral_nonneg (hp n)))
  apply ae_eq_bot.mp
  apply eventually_false_iff_eq_bot.mp
  filter_upwards [ae_all_iff.mpr (show ∀ n, ∀ᵐ q ∂ρ, G n q = 0 from hz)] with q hq
  obtain ⟨n,hn⟩ := exists_nat_gt ‖q‖
  have he := hq n
  rw [show G n q = compactCut n q * f q from rfl,compactCut,min_eq_left (by linarith),
    max_eq_right zero_le_one,one_mul] at he
  exact (hf.pos q).ne' he

/-- The positive excess is the only remaining freedom at a cluster point.
Convergence on a dense set of responses suffices for the conclusion. -/
theorem DenseQuench.identify [l.NeBot] [∀ i, IsFiniteMeasure (ν i)]
    (h : DenseQuench ν N l x γ A) (hw : PositiveWeight w) (he : windowWeight ≤ w)
    (hn : SamplingScale ν N l) (ht : Tendsto N l atTop)
    (hp : ∀ i, Propagation (ν i) (N i) B b c V)
    (hi : ∀ i, Integrable w (ν i))
    (hk : TightFamily (fun i => tilt w (ν i) (hi i)))
    (hγ : |γ| ≤ 1) (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A)
    (hu : ∀ (l' : Filter ι) [l'.NeBot], l' ≤ l → ∀ ρ : Measure Lab,
      WeightedLimit ν l' w (continuum γ x A + ρ) → ρ = 0) :
    WeightedLimit ν l w (continuum γ x A) := by
  have he' (l' : Filter ι) [l'.NeBot] (hl : l' ≤ l) (τ : FiniteMeasure Lab)
      (hτ : Tendsto (fun i => tilt w (ν i) (hi i)) l' (𝓝 τ)) :
      untilt w τ = continuum γ x A := by
    have hm : WeightedLimit ν l' w (untilt w τ) :=
      ⟨hi,hw.untilt_integrable τ,by rw [hw.tilt_untilt];exact hτ⟩
    have hs := hm.sameWindows hw he (hn.mono hl) (ht.mono_left hl) hp (h.mono hl) hγ hx hx' hA
    obtain ⟨ρ,hρ⟩ := hs.residual (windowWeight_integrable hm.limiting he)
      (continuum_window hγ hx hx' A) (continuum_positive_energy hγ x A)
    rw [hρ] at hm
    rw [hρ, hu l' hl ρ hm, add_zero]
  obtain ⟨τ,hτ,hσ⟩ := hk.converges hw he'
  rw [← hσ]
  exact ⟨hi,hw.untilt_integrable τ,by rw [hw.tilt_untilt];exact hτ⟩

theorem DenseQuench.of_reading [l.NeBot] [∀ i, IsFiniteMeasure (ν i)]
    (h : DenseQuench ν N l x γ A) (hw : PositiveWeight w) (he : windowWeight ≤ w)
    (hn : SamplingScale ν N l) (ht : Tendsto N l atTop)
    (hp : ∀ i, Propagation (ν i) (N i) B b c V)
    (hi : ∀ i, Integrable w (ν i))
    (hk : TightFamily (fun i => tilt w (ν i) (hi i)))
    (hγ : |γ| ≤ 1) (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A)
    (hf : PositiveWeight f) (hj : ∀ i, Integrable f (ν i))
    (hs : Integrable f (continuum γ x A)) (hu : ReadingUpper ν l f (continuum γ x A)) :
    WeightedLimit ν l w (continuum γ x A) := by
  refine h.identify hw he hn ht hp hi hk hγ hx hx' hA ?_
  intro l' _ hl ρ hm
  have := hw.finiteOnCompacts hm.limiting.right_of_add_measure
  exact (hm.compactLimit hw).no_excess hf hj hs (hu.mono hl)

end Quench
end

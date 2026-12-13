module

public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# An analytic zero set on the unitary group

An entire function of all the complex entries of the gates can be
tested on a single, possibly nonunitary, assignment. If it does not
vanish there, its zeros have Haar probability zero. The proof uses
recurrence under small translations and complex linearity of the
derivative. It also works for a product of gate algebras.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Topology NormedSpace

namespace Monitored

/-- A finite measure invariant under a sequence of maps tending to the
identity almost surely sees returns to any closed set along this sequence. -/
theorem ae_return {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (s : Set E) (hs : IsClosed s) (g : ℕ → E → E)
    (hg : ∀ n, Continuous (g n)) (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 x))
    (hinv : ∀ n, μ (g n ⁻¹' s) = μ s) :
    ∀ᵐ x ∂μ, x ∈ s → ∃ᶠ n in atTop, g n x ∈ s := by
  let B (n : ℕ) := ⋃ k ≥ n, g k ⁻¹' s
  have hm : ∀ n, MeasurableSet (B n) := fun _ =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      (hs.preimage (hg k)).measurableSet
  have ha : Antitone B := by
    intro m n h x hx
    obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨k, h.trans hk, hx⟩
  have hfreq (x) : x ∈ ⋂ n, B n ↔ ∃ᶠ n in atTop, g n x ∈ s := by
    simp only [B, mem_iInter, mem_iUnion, mem_preimage, frequently_atTop, exists_prop]
  have hsub : (⋂ n, B n) ⊆ s := fun x hx =>
    hs.mem_of_frequently_of_tendsto ((hfreq x).mp hx) (ht x)
  have hge : μ s ≤ μ (⋂ n, B n) := by
    rw [ha.measure_iInter (fun n => (hm n).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩]
    refine le_iInf fun n => ?_
    rw [← hinv n]
    exact measure_mono (fun x hx => mem_iUnion₂.mpr ⟨n, le_rfl, hx⟩)
  have he := ae_eq_of_subset_of_measure_ge hsub hge
    (MeasurableSet.iInter hm).nullMeasurableSet (measure_ne_top μ s)
  filter_upwards [he] with x hx h
  exact (hfreq x).mp (hx.mpr h)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A]
  [MeasurableSpace A] [OpensMeasurableSpace A]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Properties of the joint distribution used below. The algebra may
be a finite product with different matrix sizes for different gates. -/
structure UnitaryLaw (μ : Measure A) : Prop where
  unitary_ae : ∀ᵐ x ∂μ, x ∈ unitary A
  invariant : ∀ u ∈ unitary A, ∀ s : Set A, IsClosed s →
    μ ((fun x => u * x) ⁻¹' s) = μ s

variable {μ : Measure A} [IsFiniteMeasure μ]

namespace UnitaryLaw

private theorem tangent (law : UnitaryLaw μ) {f : A → F}
    (hf : AnalyticOnNhd ℂ f univ) (k : A) (hk : k ∈ skewAdjoint A) :
    ∀ᵐ x ∂μ, f x = 0 → fderiv ℂ f x (k * x) = 0 := by
  let t (n : ℕ) : ℂ := 1 / (n + 1 : ℂ)
  have ht : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => div_ne_zero one_ne_zero (Nat.cast_add_one_ne_zero n)
  let g (n : ℕ) (x : A) := exp (t n • k) * x
  have hpath (x : A) :
      HasDerivAt (fun z : ℂ => exp (z • k) * x) (k * x) 0 := by
    simpa only [zero_smul, exp_zero, one_mul] using
      (hasDerivAt_exp_smul_const k (0 : ℂ)).mul_const x
  have ht' (x : A) : Tendsto (fun n => g n x) atTop (𝓝 x) := by
    simpa only [Function.comp_def, zero_smul, exp_zero, one_mul] using
      (hpath x).continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
  have hu (n : ℕ) : exp (t n • k) ∈ unitary A := by
    let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    apply exp_mem_unitary_of_mem_skewAdjoint
    rw [skewAdjoint.mem_iff, star_smul, skewAdjoint.mem_iff.mp hk]
    simp [t]
  have hc : IsClosed {x | f x = 0} :=
    isClosed_eq (continuousOn_univ.mp hf.continuousOn) continuous_const
  filter_upwards [ae_return μ _ hc g (fun _ => continuous_const.mul continuous_id) ht'
    (fun n => law.invariant _ (hu n) _ hc)] with x hx h
  have hd := (hf _ (mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (hpath x)
  simp only [zero_smul, exp_zero, one_mul] at hd
  have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp ht
  apply (isClosed_singleton (x := (0 : F))).mem_of_frequently_of_tendsto _ hlim
  refine (hx h).mono fun n hn => ?_
  change f (exp (t n • k) * x) = 0 at hn
  simp only [Function.comp_apply, zero_add, zero_smul, exp_zero, one_mul, hn, h,
    sub_self, smul_zero, mem_singleton_iff]

private theorem direction (law : UnitaryLaw μ) {f : A → F}
    (hf : AnalyticOnNhd ℂ f univ) (z : A) :
    ∀ᵐ x ∂μ, f x = 0 → fderiv ℂ f x (z * x) = 0 := by
  have h₁ : z - star z ∈ skewAdjoint A := by
    simp [skewAdjoint.mem_iff, neg_sub]
  have h₂ : Complex.I • (z + star z) ∈ skewAdjoint A := by
    rw [skewAdjoint.mem_iff, star_smul, star_add, star_star, add_comm (star z)]
    simp [add_comm]
  filter_upwards [law.tangent hf _ h₁, law.tangent hf _ h₂] with x u v h
  specialize u h
  specialize v h
  rw [sub_mul, map_sub, sub_eq_zero] at u
  rw [smul_mul_assoc, map_smul, smul_eq_zero] at v
  have w := v.resolve_left Complex.I_ne_zero
  rw [add_mul, map_add, ← u, ← two_smul ℂ, smul_eq_zero] at w
  exact w.resolve_left two_ne_zero

variable [TopologicalSpace.SeparableSpace A]

theorem ae_fderiv_eq_zero (law : UnitaryLaw μ) {f : A → F}
    (hf : AnalyticOnNhd ℂ f univ) :
    ∀ᵐ x ∂μ, f x = 0 → fderiv ℂ f x = 0 := by
  have h : ∀ᵐ x ∂μ, ∀ n : ℕ, f x = 0 →
      fderiv ℂ f x (TopologicalSpace.denseSeq A n * x) = 0 :=
    ae_all_iff.mpr fun _ => law.direction hf _
  filter_upwards [h, law.unitary_ae] with x hx hu hz
  have he : (fun z : A => fderiv ℂ f x (z * x)) = fun _ => 0 :=
    (TopologicalSpace.denseRange_denseSeq A).equalizer
      ((fderiv ℂ f x).continuous.comp (continuous_id.mul continuous_const))
      continuous_const (funext fun n => hx n hz)
  ext y
  simpa only [mul_assoc, hu.1, mul_one, zero_apply] using
    congrFun he (y * star x)

variable [CompleteSpace F]

private theorem ae_all_zero (law : UnitaryLaw μ) {f : A → F}
    (hf : AnalyticOnNhd ℂ f univ) (n : ℕ) :
    ∀ᵐ x ∂μ, f x = 0 → iteratedFDeriv ℂ n f x = 0 := by
  induction n with
  | zero =>
    apply ae_of_all
    intro x h
    ext v
    rw [iteratedFDeriv_zero_apply, h, zero_apply]
  | succ n ih =>
    filter_upwards [ih, law.ae_fderiv_eq_zero (hf.iteratedFDeriv n)] with x hx hd h
    ext v
    rw [iteratedFDeriv_succ_apply_left, hd (hx h), zero_apply,
      zero_apply, zero_apply]

/-- A single nonzero value in the ambient complex algebra rules out
positive Haar measure for the zero set on its unitary group. -/
theorem ae_ne_zero (law : UnitaryLaw μ) {f : A → F}
    (hf : AnalyticOnNhd ℂ f univ) {y : A} (hy : f y ≠ 0) :
    ∀ᵐ x ∂μ, f x ≠ 0 := by
  have h : ∀ᵐ x ∂μ, ∀ n, f x = 0 → iteratedFDeriv ℂ n f x = 0 :=
    ae_all_iff.mpr (law.ae_all_zero hf)
  filter_upwards [h] with x hx he
  obtain ⟨p, r, hp⟩ := hf x (mem_univ x)
  have hz : ∀ (n : ℕ) (z : A), p n (fun _ => z) = 0 := by
    intro n z
    have heq := hp.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ => z)
    rw [hx n he, zero_apply, Finset.sum_const, Finset.card_univ,
      eq_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero] at heq
    exact heq.resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hnear : f =ᶠ[𝓝 x] (fun _ => (0 : F)) := by
    filter_upwards [Metric.eball_mem_nhds x hp.r_pos] with w hw
    have hsum := hp.hasSum (y := w - x) (by simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using hw)
    simp only [hz, add_sub_cancel] at hsum
    exact hsum.unique hasSum_zero
  exact hy (congrFun (hf.eq_of_eventuallyEq analyticOnNhd_const hnear) y)

/-- The form for a product of independent Haar gates. A representation
whose image is the entire unitary group transports invariance to the
gate algebra. -/
theorem haar_ae_ne_zero {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (ν : Measure G) [ν.IsMulLeftInvariant] [IsFiniteMeasure ν]
    (ρ : G →* A) (hm : Measurable ρ) (hr : range ρ = unitary A)
    {f : A → F} (hf : AnalyticOnNhd ℂ f univ) {y : A} (hy : f y ≠ 0) :
    ∀ᵐ g ∂ν, f (ρ g) ≠ 0 := by
  have h : UnitaryLaw (ν.map ρ) := by
    constructor
    · have hu : IsClosed (unitary A : Set A) := isClosed_unitary
      refine (ae_map_iff hm.aemeasurable (p := fun x => x ∈ unitary A) hu.measurableSet).mpr ?_
      exact ae_of_all ν fun g => show ρ g ∈ (unitary A : Set A) from hr ▸ mem_range_self g
    · intro u hu s hs
      obtain ⟨g, rfl⟩ := show u ∈ range ρ from hr.symm ▸ hu
      have hg : Continuous (fun x => ρ g * x) := continuous_const.mul continuous_id
      rw [Measure.map_apply hm (hs.preimage hg).measurableSet,
        Measure.map_apply hm hs.measurableSet, ← measure_preimage_mul ν g (ρ ⁻¹' s)]
      congr 1
      ext x
      simp only [mem_preimage, map_mul]
  exact ae_of_ae_map hm.aemeasurable (h.ae_ne_zero hf hy)

end UnitaryLaw

end Monitored

module

public import Kpz.Profile.WaveSquareAnalyticMean
public import Kpz.Profile.WaveSquareBounded
public import Kpz.Profile.WaveSquareMeanSquare
public import Kpz.Profile.WaveSquareObservation

/-!
# The centred angular trace as an entire random variable

Both factors of the observable have bounds on each fixed compact
set of complex angles. Subtracting the mean preserves the bounds
needed for differentiation in mean square.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {n : ℕ} {μ : Measure (Table n)} [IsProbabilityMeasure μ]

def tracePoint (μ : Measure (Table n)) (a z : ℂ) (A : Table n) :=
  Table.observation 1 (spectral 1 a,spectral 1 (a+z)) A -
    angularMean μ (Table.loop 1) (a,a+z)

omit [IsProbabilityMeasure μ] in
lemma tracePoint_measurable (a z : ℂ) :
    AEStronglyMeasurable (tracePoint μ a z) μ :=
  ((Table.observation_continuous _ _).sub continuous_const).aestronglyMeasurable

lemma Local.angular_pair (h : Local μ) (c : ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hz : ∀ z, f z ≠ 0) :
    MatrixBound μ (ball c 2) (fun z => Table.loop 1 (f z)) ∧
      MatrixBound μ (ball c 2) (fun z => Table.back 1 (f z)) := by
  have hs : Continuous (fun z => near 1 (f z)) :=
    continuous_iff_continuousAt.mpr fun z => (near_diff 1 (hf z)).continuousAt
  have ht : Continuous (fun z => far 1 (f z)) :=
    continuous_iff_continuousAt.mpr fun z => (far_diff 1 (hf z) (hz z)).continuousAt
  have hc := isCompact_closedBall c (2:ℝ)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hs.continuousOn
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn ht.continuousOn
  exact h.both 1 (max A B) fun z he =>
    ⟨le_max_of_le_left (hA z (ball_subset_closedBall he)),
      le_max_of_le_right (hB z (ball_subset_closedBall he))⟩

variable (h : Local μ) (ha : ∀ᵐ A ∂μ, A.Factorization)

include h ha

lemma tracePoint_domination (a c : ℂ) :
    Dominated μ (ball c 2) (tracePoint μ a) := by
  have hu := (h.angular_pair c (f:=fun _ => spectral 1 a)
    (differentiable_const _) (fun _ => spectral_ne _ _)).2
  have hv := (h.angular_pair c (f:=fun z => spectral 1 (a+z))
    (by unfold spectral; fun_prop) (fun _ => spectral_ne _ _)).1
  have hf : Differentiable ℂ (fun z => angularMean μ (Table.loop 1) (a,a+z)) :=
    (entire_angles (h.analytic ha 1)).comp
      ((differentiable_const _).prodMk (differentiable_const _ |>.add differentiable_id))
  obtain ⟨B,hB⟩ := (isCompact_closedBall c (2:ℝ)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hh : Dominated μ (ball c 2) (fun z _ => -angularMean μ (Table.loop 1) (a,a+z)) := by
    intro k
    refine ⟨_,integrable_const (B^(2*k)),.of_forall fun _ z hz => ?_⟩
    rw [norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB z (ball_subset_closedBall hz)) _
  unfold tracePoint
  simp only [sub_eq_add_neg,Table.observation]
  exact (hu.mul hv).normalized.add hh

lemma tracePoint_mem (a z : ℂ) : MemLp (tracePoint μ a z) 2 μ :=
  (tracePoint_domination h ha a z).l2 (tracePoint_measurable _ _)

def centred (a z : ℂ) := (tracePoint_mem h ha a z).toLp (tracePoint μ a z)

lemma centred_ae (a z : ℂ) : ∀ᵐ A ∂μ, centred h ha a z A = tracePoint μ a z A :=
  (tracePoint_mem h ha a z).coeFn_toLp

lemma centred_square (a z : ℂ) :
    ‖centred h ha a z‖^2 = ∫ A, ‖tracePoint μ a z A‖^2 ∂μ :=
  l2_squared _ (centred_ae h ha a z)

theorem centred_entire (a : ℂ) : Differentiable ℂ (centred h ha a) := by
  intro c
  apply (tracePoint_domination h ha a c).l2_derivative _ (tracePoint_measurable a)
    (centred_ae h ha a)
  filter_upwards [ha] with A hA
  have hp : Differentiable ℂ (fun z : ℂ => (a,a+z)) := by fun_prop
  exact (((entire_angles (hA.holomorphic 1)).comp hp).sub
    ((entire_angles (h.analytic ha 1)).comp hp)).differentiableOn

end Kpz.Profile.UniformColour.Certificate.Square.Disk

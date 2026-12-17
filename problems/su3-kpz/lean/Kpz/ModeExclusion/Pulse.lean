import Kpz.ModeExclusion.Separation

/-!
# Spatial tests at ballistic distances

Draw two independent positions from a common pulse on [0,1]. Their
difference gives a test supported on [-1,1], and averaging a covariance
against it amounts to pairing two spatial averages. This is useful even
when the velocities of the proposed modes are dense.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


abbrev Kernel := ℝ → ℝ → ℝ

/-- A localized probability pulse with a bounded spatial density. -/
structure Pulse where
  μ : Measure ℝ
  probability : IsProbabilityMeasure μ
  inside : ∀ᵐ u ∂μ, u ∈ Set.Icc (0:ℝ) 1
  K : ℝ
  nonnegative : 0 ≤ K
  concentration : ∀ x r : ℝ, 0 < r → μ.real (Set.Icc (x-r) (x+r)) ≤ K*r

attribute [instance] Pulse.probability

/-- A single mode has vanishing signal at every positive velocity
distance from its drift. The constants need not be uniform in modes. -/
def OffDrift (f : Kernel) (w : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ t : ℝ in atTop, ∀ v : ℝ, δ ≤ |v-w| → t * |f t (t*v)| ≤ ε

namespace Pulse

variable (P : Pulse)

def sample (x d : ℝ) (f : ℝ → ℝ) : ℝ :=
  d * ∫ z, f (x + d * (z.1-z.2)) ∂P.μ.prod P.μ

def signal (f : Kernel) : Signal :=
  fun n j t => P.sample (t * center j) (t * radius n) (f t)

lemma support :
    ∀ᵐ z ∂P.μ.prod P.μ, z.1 ∈ Set.Icc (0:ℝ) 1 ∧ z.2 ∈ Set.Icc (0:ℝ) 1 :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
    (P.inside.mono fun _ h => P.inside.mono fun _ g => ⟨h,g⟩)

lemma localizes_sample {f : Kernel} {w x u : ℝ} (h : OffDrift f w)
    (hr : 0 < u) (hj : u < |w-x|) :
    Tendsto (fun t => P.sample (t*x) (t*u) (f t)) atTop (𝓝 0) := by
  have hd : 0 < |w-x| - u := sub_pos.mpr hj
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℝ),h _ hd (ε/2/u) (by positivity)]
    with t ht htl
  have hs : ∀ᵐ z ∂P.μ.prod P.μ,
      ‖f t (t*x + t*u*(z.1-z.2))‖ ≤ ε/2/u/t := by
    filter_upwards [P.support] with z hz
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hz
    have he : |u*(z.1-z.2)| ≤ u := by
      rw [abs_mul,abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (abs_le.mpr ⟨by linarith,by linarith⟩)
    have he' : |w-x| - u ≤ |x + u*(z.1-z.2) - w| := by
      rw [abs_sub_comm _ w]
      exact sub_le_iff_le_add.mpr ((abs_sub_le w (x + u*(z.1-z.2))
        (x)).trans (add_le_add le_rfl (by rw [add_sub_cancel_left]; exact he)))
    rw [Real.norm_eq_abs,le_div_iff₀ ht,mul_comm _ t,
      show t*x + t*u*(z.1-z.2) = t*(x + u*(z.1-z.2)) by ring]
    exact htl _ he'
  have hu := norm_integral_le_of_norm_le_const hs
  simp [measureReal_def] at hu
  rw [dist_zero_right,sample,norm_mul,Real.norm_of_nonneg (mul_pos ht hr).le]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (mul_pos ht hr).le)
  field_simp
  linarith

lemma localizes {f : Kernel} {w : ℝ} (h : OffDrift f w) :
    Localized (P.signal f) w := by
  exact fun _ j hj => P.localizes_sample h (radius_pos j.pos) (lt_of_not_ge hj)

theorem sample_sum {ι : Type*} [Countable ι] {α : ι → ℝ}
    (hs : Summable fun i => α i ^ 2) {f : ι → Kernel} {g : Kernel} {M : ℝ}
    (hm : ∀ i t, 0 < t → Measurable (f i t))
    (hb : ∀ i t x, 0 < t → |f i t x| ≤ M)
    (he : ∀ t x, 0 < t → HasSum (fun i => α i ^ 4 * f i t x) (g t x))
    (x d t : ℝ) (ht : 0 < t) :
    HasSum (fun i => α i ^ 4 * P.sample x d (f i t)) (P.sample x d (g t)) := by
  let y := fun z : ℝ × ℝ => x + d * (z.1-z.2)
  have h : HasSum (fun i => ∫ z, α i ^ 4 * f i t (y z) ∂P.μ.prod P.μ)
      (∫ z, g t (y z) ∂P.μ.prod P.μ) := by
    refine hasSum_integral_of_dominated_convergence (fun i _ => α i ^ 4 * M) ?_ ?_ ?_
      (integrable_const _) (Eventually.of_forall fun z => he _ _ ht)
    · exact fun i => (((hm i t ht).comp (by unfold y; fun_prop : Measurable y)).const_mul
        (α i ^ 4)).aestronglyMeasurable
    · intro i
      refine Eventually.of_forall fun z => ?_
      rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ α i ^ 4),Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb i t _ ht) (by positivity)
    · exact Eventually.of_forall fun _ => (summable_fourth hs).mul_right _
  simpa only [sample,y,integral_const_mul,mul_left_comm d] using
    h.mul_left d

theorem signal_sum {ι : Type*} [Countable ι] {α : ι → ℝ}
    (hs : Summable fun i => α i ^ 2) {f : ι → Kernel} {g : Kernel} {M : ℝ}
    (hm : ∀ i t, 0 < t → Measurable (f i t))
    (hb : ∀ i t x, 0 < t → |f i t x| ≤ M)
    (he : ∀ t x, 0 < t → HasSum (fun i => α i ^ 4 * f i t x) (g t x))
    (n : ℕ) (j : Fin n) (t : ℝ) (ht : 0 < t) :
    HasSum (fun i => α i ^ 4 * P.signal (f i) n j t) (P.signal g n j t) := by
  exact P.sample_sum hs hm hb he _ _ t ht

end Pulse
end Kpz.ModeExclusion

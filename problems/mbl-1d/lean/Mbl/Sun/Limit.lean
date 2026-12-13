module

public import Mbl.Sun.Increment
public import Mbl.Sun.Summable

/-!
# The thermodynamic limit of the trace autocorrelation

Summable root mean square couplings give convergence uniformly on
every compact time interval. The same random loss which controls the
finite systems controls this limiting autocorrelation at every time.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence.Chain

open Matrix MeasureTheory Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (C : Chain ι)
variable {ν : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] {B : ℕ → ℝ}

omit [Nonempty ι] in
theorem summable_ae (hb : C.Moments ν B) (hs : Summable fun n => Real.sqrt (B (n+1))) :
    ∀ᵐ ω ∂Measure.infinitePi ν, Summable fun n => C.increment n ω := by
  let X (n : ℕ) (x : Sample n) := hsSq (C.W n x)
  have ha (n : ℕ) : Integrable (X n) ((Measure.infinitePi ν).map (take n)) := by
    rw [take_law]
    exact hb.finite n
  refine summable_sqrt_ae (X := fun n => X n ∘ take n) (fun _ _ => hsSq_nonneg _)
    (fun n => (ha n).comp_measurable (take_measurable n)) (fun n => ?_) hs
  simp only [Function.comp_apply]
  rw [← integral_map (take_measurable n).aemeasurable (ha n).aestronglyMeasurable, take_law]
  exact hb.mean n

/-- Limit of the trace correlation as spins are added. The convergence
assertion is conditional on summability of the normalized interactions. -/
def limit (ω : ℕ → ℝ) (t : ℝ) : ℝ :=
  limUnder atTop fun n => C.amplitude n ω t

variable {ω : ℕ → ℝ}

theorem amplitude_tendsto (hs : Summable (fun n => C.increment n ω)) (t : ℝ) :
    Tendsto (fun n => C.amplitude n ω t) atTop (𝓝 (C.limit ω t)) :=
  tendsto_nhds_limUnder <| cauchySeq_tendsto_of_complete <| cauchySeq_of_summable_dist
    (Summable.of_nonneg_of_le (fun _ => dist_nonneg)
      (fun n => C.amplitude_dist n ω t) (hs.mul_left _))

theorem dist_limit (hs : Summable (fun n => C.increment n ω)) (n : ℕ) (t : ℝ) :
    dist (C.amplitude n ω t) (C.limit ω t) ≤
      2 * |t| * (∑' m, C.increment (m+n) ω) := by
  have h := dist_le_tsum_of_dist_le_of_tendsto (fun k => 2 * |t| * C.increment k ω)
    (fun k => C.amplitude_dist k ω t) (hs.mul_left _) (C.amplitude_tendsto hs t) n
  simpa only [Nat.add_comm n, tsum_mul_left] using h

theorem uniform_limit (hs : Summable (fun n => C.increment n ω)) (T : ℝ) :
    TendstoUniformlyOn (fun n => C.amplitude n ω) (C.limit ω) atTop (Set.Icc (-T) T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hh := (tendsto_sum_nat_add fun n => C.increment n ω).const_mul (2 * T)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hε)] with n hn
  intro t ht
  rw [dist_comm]
  exact (C.dist_limit hs n t).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by norm_num))
    (tsum_nonneg fun _ => C.increment_nonneg _ ω)) hn)

lemma amplitude_continuous (n : ℕ) (ω : ℕ → ℝ) : Continuous (C.amplitude n ω) := by
  let H := (C.run n).H (take n ω)
  have he : Continuous (fun t : ℝ => propagator H t) := by
    let : NormedAlgebra ℚ (Matrix (States ι n) (States ι n) ℂ) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  exact (Complex.continuous_re.comp
    (((he.mul continuous_const).mul he.star).mul continuous_const).matrix_trace).div_const _

theorem limit_continuous (hs : Summable (fun n => C.increment n ω)) :
    Continuous (C.limit ω) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h := (C.uniform_limit hs (|t|+1)).continuousOn <|
    (Eventually.of_forall fun n => (C.amplitude_continuous n ω).continuousOn).frequently
  exact h.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))

theorem limit_deficit (hs : Summable (fun n => C.increment n ω)) (t : ℝ) :
    1 - C.limit ω t ≤ C.loss ω :=
  le_of_tendsto (tendsto_const_nhds.sub (C.amplitude_tendsto hs t))
    (Eventually.of_forall fun n => C.deficit_le_loss_all n ω t)

theorem geometric_summable {b : ℕ} {G α : ℝ} (hG : 0 ≤ G) (hα : 0 < α)
    (ha : α < 1 / Real.sqrt 2) :
    Summable (fun n : ℕ => Real.sqrt (G * (α^(b+(n+1+1)))^2)) := by
  have he : α < 1 := by
    have h : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    exact ha.trans ((div_lt_one (by positivity : 0 < Real.sqrt 2)).mpr h)
  refine ((summable_geometric_of_lt_one hα.le he).mul_left
    (Real.sqrt G * α^(b+2))).congr fun n => ?_
  rw [Real.sqrt_mul hG, Real.sqrt_sq (by positivity), mul_assoc, ← pow_add,
    show b+2+n = b+(n+1+1) by omega]

theorem limiting_memory {b : ℕ} {α G ρ : ℝ} (hN : (Fintype.card ι : ℝ) ≤ 2^b)
    (hν : ∀ j, BoundedDensity (ν j) ρ)
    (hG : 0 ≤ G) (hα : 0 < α) (hcrit : α < 1 / Real.sqrt 2)
    (hb : C.Moments ν (fun j => G * (α^(b+(j+1)))^2)) :
    Integrable C.loss (Measure.infinitePi ν) ∧
    (∫ ω, C.loss ω ∂Measure.infinitePi ν) ≤
      8 * ρ * (Real.pi * G + 1) * (Real.sqrt 2 * α)^(b+1) /
        (1 - Real.sqrt (Real.sqrt 2 * α))^2 ∧
    ∀ᵐ ω ∂Measure.infinitePi ν,
      (∀ T, TendstoUniformlyOn (fun n => C.amplitude n ω) (C.limit ω)
        atTop (Set.Icc (-T) T)) ∧ Continuous (C.limit ω) ∧
      (∀ n t, 1 - C.amplitude n ω t ≤ C.loss ω) ∧
      ∀ t, 1 - C.limit ω t ≤ C.loss ω := by
  refine ⟨C.integrable_loss _, C.infinite_memory hN hν hG hα hcrit hb, ?_⟩
  filter_upwards [C.summable_ae hb (geometric_summable hG hα hcrit)] with x hx
  exact ⟨C.uniform_limit hx, C.limit_continuous hx,
    fun n => C.deficit_le_loss_all n x, C.limit_deficit hx⟩

end Mbl.Sun.Sequence.Chain

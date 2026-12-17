import Kpz.ModeExclusion.Harmonic
import Kpz.ModeExclusion.Variational

/-!
# Using all time lags of a traveling pulse

When a field has a scalar transport component with a diffuse range of
velocities, summing its covariances over lags produces a logarithmic
lower bound. Here we show that a sum of independent stationary modes
cannot have this property, even for a countable dense set of drifts.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


def Pulse.lag (P : Pulse) (f : Kernel) (v t : ℝ) (j : ℕ) : ℝ :=
  P.sample ((((j:ℝ)+1)*t)*v) t (f (((j:ℝ)+1)*t))

def HarmonicSignal (P : Pulse) (f : Kernel) (S : Set ℝ) : Prop :=
  ∀ v ∈ S, ∃ b C : ℝ, 0 < b ∧ ∀ m, ∃ᶠ t in atTop,
    b*scale m - C ≤ total m (P.lag f v t)

lemma Pulse.lag_limit (P : Pulse) {f : Kernel} {w v : ℝ} {j : ℕ} (h : OffDrift f w)
    (hj : ¬ |w-v| ≤ 1/((j:ℝ)+1)) :
    Tendsto (fun t => P.lag f v t j) atTop (𝓝 0) := by
  have h₀ : 0 < (j:ℝ) + 1 := by positivity
  have ht : Tendsto (fun t : ℝ => ((j:ℝ)+1)*t) atTop atTop :=
    Tendsto.const_mul_atTop h₀ tendsto_id
  refine ((P.localizes_sample h (by positivity) (lt_of_not_ge hj)).comp ht).congr ?_
  intro t
  simp only [Function.comp_apply,lag]
  rw [show ((j:ℝ)+1)*t*(1/((j:ℝ)+1)) = t by field_simp]

lemma total_tendsto {g : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (h : ∀ j, Tendsto (g j) atTop (𝓝 (a j))) (m : ℕ) :
    Tendsto (fun t => total m (fun j => g j t)) atTop (𝓝 (total m a)) :=
  tendsto_finsetSum (range m) fun j _ => (h j).const_mul (tent m j)

open scoped Classical

theorem HarmonicSignal.contradiction {P : Pulse} {F : Kernel} {S : Set ℝ}
    {ι : Type*} [Countable ι] {w a : ι → ℝ}
    (h : HarmonicSignal P F S) (hS : volume S ≠ 0)
    (ha : ∀ i, 0 ≤ a i) (hs : Summable a)
    (hup : ∀ v ∈ S, ∀ j, ∃ g : ℝ → ℝ,
      Tendsto g atTop (𝓝 (near w a v j)) ∧ ∀ᶠ t in atTop, P.lag F v t j ≤ g t) :
    False := by
  refine no_harmonic_drifts (w:=w) ha hs hS fun v hv => ?_
  obtain ⟨b,C,hb,hl⟩ := h v hv
  choose g hg hu using hup v hv
  refine ⟨b,C,hb,fun m => ge_of_tendsto_of_frequently (total_tendsto hg m) ?_⟩
  have hu' : ∀ᶠ t in atTop, ∀ j ∈ range m, P.lag F v t j ≤ g j t :=
    (eventually_all_finset _).2 fun j _ => hu j
  exact ((hl m).and_eventually hu').mono fun _ h => h.1.trans (total_mono m h.2)

open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {ι : Type*} {α w : ι → ℝ} {Z : ι → Process Ω} {B : Process Ω'}
    {r : ℝ≥0} {P : Pulse} {S : Set ℝ}

theorem HarmonicSignal.no_independent_sum [Countable ι]
    (h : HarmonicSignal P (statistic ν B) S) (hS : volume S ≠ 0)
    (hr : 0 < r) (hs : Summable fun i => α i ^ 2)
    (hz : ∀ i, Stationary μ (Z i) r) (hd : ∀ i, Resampled μ (Z i) (w i) r) :
    ¬ IndependentSum μ Z α ν B := by
  intro he
  have hp := P.nonnegative
  have hM := budget_nonneg r
  let G := fun i => statistic μ (change (Z i))
  let K := 14 * budget r * P.K * r
  refine h.contradiction (w:=w) hS (a:=fun i => α i ^ 4 * K)
    (fun i => by unfold K; positivity) ((summable_fourth hs).mul_right K) fun v _ j => ?_
  refine mode_majorant (u:=fun i t => α i ^ 4 * P.lag (G i) v t j)
    (fun i => |w i-v| ≤ 1/((j:ℝ)+1))
    (a:=fun i => α i ^ 4 * K) (fun i => by unfold K; positivity)
    ((summable_fourth hs).mul_right K) ?_ ?_ ?_
  · intro i t ht
    obtain ⟨X,Y,e⟩ := (hz i).components (show 0 < ((j:ℝ)+1)*t by positivity)
    exact mul_le_mul_of_nonneg_left (e.sample_upper P (by exact_mod_cast hr) _ ht) (by positivity)
  · intro i hi
    simpa using (P.lag_limit (hd i).localizes hi).const_mul (α i ^ 4)
  · intro t ht
    refine P.sample_sum hs (f:=G) (M:=14 * budget r + 12 * (budget r)^2)
      ?_ (fun i _ x h => (hz i).cumulant_bound h x) (he.cumulants hs hz) _ _ _ (by positivity)
    intro i s hs'
    obtain ⟨X,Y,e⟩ := (hz i).components hs'
    exact e.continuous.measurable

theorem HarmonicSignal.excludes_variational [Countable ι]
    (h : HarmonicSignal P (statistic ν B) S) (hS : volume S ≠ 0)
    (hr : 0 < r) (hs : Summable fun i => α i ^ 2)
    (hz : ∀ i, VariationalMode μ (Z i) (w i) r) :
    ¬ IndependentSum μ Z α ν B :=
  h.no_independent_sum hS hr hs (fun i => (hz i).stationary) (fun i => (hz i).resamples)

theorem HarmonicSignal.excludes_finite [Fintype ι]
    (h : HarmonicSignal P (statistic ν B) S) (hS : volume S ≠ 0)
    (hr : 0 < r) (hz : ∀ i, VariationalMode μ (Z i) (w i) r)
    (hi : ∀ t x : ℝ, 0 < t → iIndepFun (fun i => change (Z i) t x) μ) (α : ι → ℝ) :
    ¬ ∀ t x : ℝ, 0 < t → IdentDistrib (modeSum α Z t x univ) (B t x) μ ν :=
  fun he => h.excludes_variational hS hr (hasSum_fintype fun i => α i ^ 2).summable hz
    (IndependentSum.of_finite hi he)

end Kpz.ModeExclusion

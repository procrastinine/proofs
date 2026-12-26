import Kpz.ThermalTransport.WaveStrength
import Kpz.ThermalTransport.Asymmetry

/-!
# A temperature bound on the current spectrum

Ward's identity removes the squared momentum from the spin sum rule.
The resulting integral against the current measure has a bounded
continuous integrand, so its bound extends to zero momentum.

-/

noncomputable section

open Matrix Finset MeasureTheory Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalTransport.SumRule

open scoped BoundedContinuousFunction

variable {β J : ℝ}

def multiplier (β : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (kubo β) (kubo_continuous β) 1 fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (kubo_mem β ω).1]
    exact (kubo_mem β ω).2

lemma kubo_integrable (β : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (kubo β) μ := (multiplier β).integrable μ

lemma oscillator_nonneg (hb : 0 ≤ β) (ω : ℝ) : 0 ≤ oscillator β ω := by
  rw [oscillator_eq]
  exact mul_nonneg (by positivity) (kubo_mem β ω).1

lemma oscillator_integrable (X : Spectrum) (k : ℝ) (hb : 0 ≤ β) :
    Integrable (oscillator β) (X.S k) := by
  refine ((X.spin_sq_integrable k).const_mul β).mono'
    (oscillator_continuous β).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (oscillator_nonneg hb ω),oscillator_eq]
  exact mul_le_of_le_one_right (by positivity) (kubo_mem β ω).2

lemma untruncate (μ : Measure ℝ) [IsFiniteMeasure μ] (hb : 0 ≤ β)
    (hi : Integrable (oscillator β) μ)
    (h : ∀ f : ℝ →ᵇ ℝ, (∀ ω, f ω ≤ oscillator β ω) → (∫ ω, f ω ∂μ) ≤ J) :
    (∫ ω, oscillator β ω ∂μ) ≤ J := by
  let f (n : ℕ) : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => min (oscillator β ω) n) ((oscillator_continuous β).min continuous_const) n
    fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (oscillator_nonneg hb _) (by positivity))]
      exact min_le_right _ _
  have ht : Tendsto (fun n => ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, oscillator β ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (oscillator β)
      (fun n => (f n).continuous.aestronglyMeasurable) hi (fun n => ae_of_all _ fun ω => ?_)
      (ae_of_all _ fun ω => ?_)
    · change ‖min (oscillator β ω) (n:ℝ)‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (oscillator_nonneg hb _) (by positivity))]
      exact min_le_left _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
        (oscillator β ω))] with n hn
      exact (min_eq_left hn).symm
  exact le_of_tendsto ht (Eventually.of_forall fun n => h (f n) fun _ => min_le_left _ _)

lemma ward_strength (X : Spectrum) (β k : ℝ) :
    (∫ ω, oscillator β ω ∂X.S k) = Dk k^2 * (β * ∫ ω, kubo β ω ∂X.I k) := by
  have hf : Measurable fun ω : ℝ => ENNReal.ofReal (ω^2) := by fun_prop
  have h := integral_withDensity_eq_integral_toReal_smul (μ := X.S k) hf
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun ω => β * kubo β ω)
  rw [X.ward,integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,integral_const_mul] at h
  rw [h]
  exact integral_congr_ae (ae_of_all _ fun ω => by
    simp only [oscillator_eq,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]; ring)

/-- A common upper bound on the response, at all momenta. -/
def Bounded (X : Spectrum) (β J : ℝ) : Prop :=
  ∀ k, β * (∫ ω, kubo β ω ∂X.I k) ≤ J

theorem bounded_of_spin (X : Spectrum) (hw : ThermalCurrent.Weak X.I) (hb : 0 ≤ β)
    (h : ∀ k, ∀ f : ℝ →ᵇ ℝ, (∀ ω, f ω ≤ oscillator β ω) →
      (∫ ω, f ω ∂X.S k) ≤ J * Dk k^2) : Bounded X β J := by
  refine momentum_closed (s := {k | β * (∫ ω, kubo β ω ∂X.I k) ≤ J})
    (isClosed_le (continuous_const.mul (hw (multiplier β))) continuous_const) ?_
  intro k hk
  have hu := untruncate (X.S k) hb (oscillator_integrable X k hb) (h k)
  rw [ward_strength,mul_comm J] at hu
  exact le_of_mul_le_mul_left hu (sq_pos_of_ne_zero hk)

theorem current_bound {d : ℕ} [NeZero d] {η : Bond d} {q : One d}
    (G : GibbsLimit η β) (hc : η.Conserves q) (hq : qᴴ = q) (hp : 0 < G.susceptibility q) :
    Bounded (G.charge q hc hp).spectrum.symm |β| (cost η q/G.susceptibility q) :=
  bounded_of_spin _ (G.charge q hc hp).weak_symm_current (abs_nonneg β)
    (spin_minorant G hc hq hp)

end Kpz.ThermalTransport.SumRule

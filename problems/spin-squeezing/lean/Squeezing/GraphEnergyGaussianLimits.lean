module

public import Squeezing.GraphEnergyGaussianParameters
public import Squeezing.SpectrumGaussian

@[expose] public section

/-!
# Gaussian charge limits for a sequence of finite samples

The energy and charge operators can vary with the system size. Their
common eigenbasis defines a probability measure for the rescaled charge.
Convergence follows for the physical characteristic function as well
as the first two moments, so the limiting susceptibility is identified.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Filter RotationSpectrum MeasureTheory ProbabilityTheory
open scoped Topology
variable {N : ℕ} {w : Magnet N} {n : ℕ → ℕ} {H Q : ∀ k, Op (n k)}
  {b A L E : ℕ → ℝ} {β a K : ℝ}

def law (w : Magnet N) (β : ℝ) :=
  empirical (w.frame.prob β) (fun i => (w.frame.prob_pos β i).le)
    (w.frame.prob_sum β) (charge w.frame)

theorem law_char (w : Magnet N) (β t : ℝ) :
    charFun (law w β : Measure ℝ) t = characteristic w.H w.Q β t := by
  rw [charFun_apply_real,law,empirical_integral,characteristic_eq w.frame]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Complex.ofReal_mul]

structure Limit (W : ∀ k, Magnet (n k)) (b : ℕ → ℝ) (β a : ℝ) : Prop where
  centered : Tendsto (fun k => step (n k) * gibbs (W k).H (W k).Q (b k)) atTop (𝓝 0)
  second : Tendsto (fun k => gibbs (W k).H ((W k).Q^2) (b k) / n k) atTop (𝓝 (1/a))
  susceptibility : Tendsto (fun k => Gaussian.susceptibility (W k).H (W k).Q (b k))
    atTop (𝓝 (β/a))
  characteristic : ∀ {t : ℝ} {T : ℕ → ℝ}, Tendsto T atTop (𝓝 t) →
    Tendsto (fun k => Gaussian.characteristic (W k).H (W k).Q (b k) (T k))
      atTop (𝓝 (Real.exp (-(t^2)/(2*a)):ℂ))
  distribution : Tendsto (fun k => law (W k) (b k)) atTop (𝓝 (normal a))

theorem estimates_limit {W : ∀ k, Magnet (n k)}
    (h : ∀ᶠ k in atTop, Estimates (W k).H (W k).Q (b k) (A k) (L k) (E k))
    (ha : 0 < a) (hb : Tendsto b atTop (𝓝 β)) (hA : Tendsto A atTop (𝓝 a))
    (hL : Tendsto L atTop (𝓝 K)) (hE : Tendsto E atTop (𝓝 0)) :
    Limit W b β a := by
  have hc : Tendsto (fun k => step (n k) * gibbs (W k).H (W k).Q (b k)) atTop (𝓝 0) := by
    have hh : Tendsto (fun k => centerCost (L k) (A k)*E k) atTop (𝓝 0) := by
      simpa only [mul_zero,centerCost,Pi.div_apply] using
        (((response_tendsto ha hL hA (tendsto_const_nhds (x:=(0:ℝ)))).div hA ha.ne').mul hE)
    apply (tendsto_const_nhds (x:=(0:ℝ))).congr_dist
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
    filter_upwards [h] with k hk
    rw [dist_comm,Real.dist_eq,sub_zero]
    exact hk.center
  have hs : Tendsto (fun k => gibbs (W k).H ((W k).Q^2) (b k) / n k) atTop (𝓝 (1/a)) := by
    have hh : Tendsto (fun k => varianceCost (L k) (A k)*E k) atTop (𝓝 0) := by
      simpa only [mul_zero,varianceCost,Pi.div_apply] using
        (((response_tendsto ha hL hA (tendsto_const_nhds (x:=(1:ℝ)))).div hA ha.ne').mul hE)
    apply (tendsto_const_nhds.div hA ha.ne').congr_dist
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
    filter_upwards [h] with k hk
    rw [dist_comm,Real.dist_eq]
    exact hk.variance
  have hf {t : ℝ} {T : ℕ → ℝ} (hT : Tendsto T atTop (𝓝 t)) :
      Tendsto (fun k => characteristic (W k).H (W k).Q (b k) (T k))
        atTop (𝓝 (Real.exp (-(t^2)/(2*a)):ℂ)) := by
    have hh : Tendsto (fun k => fourierCost (L k) (A k) (T k)*E k) atTop (𝓝 0) := by
      simpa only [mul_zero,fourierCost,Pi.div_apply] using ((((hT.div hA ha.ne').abs.const_mul 2).mul
        (response_tendsto ha hL hA hT.abs)).mul hE)
    have ht := ((Real.continuous_exp.tendsto _).comp
      ((hT.pow 2).neg.div (hA.const_mul 2) (by positivity))).ofReal
    apply ht.congr_dist
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
    filter_upwards [h] with k hk
    rw [dist_comm,dist_eq_norm]
    exact hk.characteristic _
  refine ⟨hc,hs,?_,hf,?_⟩
  · have hh := hb.mul (hs.sub (hc.pow 2))
    rw [zero_pow (by decide : 2 ≠ 0),sub_zero,mul_one_div] at hh
    refine hh.congr fun i => ?_
    rw [susceptibility,mul_pow,step_sq]
    ring
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  simp only [law_char,normal_char ha]
  exact hf tendsto_const_nhds

end Squeezing.GraphEnergy.Gaussian

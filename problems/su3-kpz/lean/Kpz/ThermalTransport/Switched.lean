import Kpz.ThermalTransport.Strength
import Kpz.ThermalTransport.ProfileRate

/-!
# The canonical response and the symmetrized second moment

In a response to a static field the logarithmic mean replaces the
arithmetic mean of the two Gibbs populations. Multiplying by their
ratio gives a continuous test of the current measure, even at zero
frequency. Its value at momentum zero is the curvature of the change
of the spin correlation.
-/

noncomputable section

open Matrix Finset MeasureTheory Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalTransport.SumRule

open scoped BoundedContinuousFunction

variable {X : Spectrum} {β J t : ℝ}

def switched (X : Spectrum) (β k t : ℝ) :=
  ∫ ω, fejer t ω * kubo β ω ∂X.I k

def change (X : Spectrum) (β k t : ℝ) :=
  ∫ ω, (1 - Real.cos (ω*t)) * kubo β ω ∂X.S k

def test (β t : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun ω => fejer t ω * kubo β ω)
    ((fejer_continuous t).mul (kubo_continuous β)) (t^2) fun ω => by
      rw [Real.norm_of_nonneg (mul_nonneg (fejer_nonneg _ _) (kubo_mem _ _).1)]
      exact (mul_le_of_le_one_right (fejer_nonneg _ _) (kubo_mem _ _).2).trans (fejer_le_sq _ _)

lemma switched_integrable (X : Spectrum) (β k t : ℝ) :
    Integrable (fun ω => fejer t ω * kubo β ω) (X.I k) := (test β t).integrable _

lemma switched_nonneg (X : Spectrum) (β k t : ℝ) : 0 ≤ switched X β k t :=
  integral_nonneg fun _ => mul_nonneg (fejer_nonneg _ _) (kubo_mem _ _).1

lemma switched_le (X : Spectrum) (β k t : ℝ) : switched X β k t ≤ X.variance k t :=
  integral_mono (switched_integrable X β k t) (X.fejer_integrable k t) fun _ =>
    mul_le_of_le_one_right (fejer_nonneg _ _) (kubo_mem _ _).2

lemma change_eq (X : Spectrum) (β k t : ℝ) :
    2 * change X β k t = Dk k ^ 2 * switched X β k t := by
  have hf : Measurable fun ω : ℝ => ENNReal.ofReal (ω^2) := by fun_prop
  have h := integral_withDensity_eq_integral_toReal_smul (μ := X.S k) hf
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun ω => fejer t ω * kubo β ω)
  rw [X.ward,integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul] at h
  rw [change,← integral_const_mul,switched,h]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,← mul_assoc,fejer_mul]

lemma punctured : ∀ᶠ k : ℝ in 𝓝[≠] 0, Dk k ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num))] with k hk hk'
  have he : k ≠ 0 := hk
  have hp : 0 < 1-k^2 := by nlinarith [hk'.1,hk'.2]
  have hu := Kpz.Profile.dispersion_error k
  intro h
  rw [h] at hu
  nlinarith [mul_pos hp (sq_pos_of_ne_zero he)]

theorem curvature (hw : ThermalCurrent.Weak X.I) (β t : ℝ) :
    Tendsto (fun k => 2*change X β k t / Dk k^2) (𝓝[≠] 0) (𝓝 (switched X β 0 t)) := by
  have hc : Continuous fun k => switched X β k t := hw (test β t)
  refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [punctured] with k hk
  rw [change_eq,mul_div_cancel_left₀ _ (pow_ne_zero _ hk)]

lemma Bounded.switched_bound (h : Bounded X β J) (hb : 0 < β) (k t : ℝ) :
    switched X β k t ≤ J * (t^2/β) := by
  calc
    _ ≤ ∫ ω, t^2*kubo β ω ∂X.I k :=
      integral_mono (switched_integrable X β k t) ((kubo_integrable β _).const_mul _) fun ω =>
        mul_le_mul_of_nonneg_right (fejer_le_sq _ _) (kubo_mem _ _).1
    _ = (β * (∫ ω, kubo β ω ∂X.I k)) * (t^2/β) := by rw [integral_const_mul]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (h k) (by positivity)

lemma fejer_quad (t ω : ℝ) : ω^2*fejer t ω ≤ 4 := by
  rw [fejer_mul]
  linarith [Real.neg_one_le_cos (ω*t)]

lemma fejer_linear (ht : 0 ≤ t) (ω : ℝ) : |ω| *fejer t ω ≤ 2*t := by
  have hh : (|ω| *fejer t ω)^2 ≤ (2*t)^2 := by
    rw [mul_pow,sq_abs]
    nlinarith [mul_le_mul_of_nonneg_right (fejer_quad t ω) (fejer_nonneg t ω),fejer_le_sq t ω]
  exact le_of_sq_le_sq hh (by positivity)

lemma fejer_loss (hb : 0 ≤ β) (ht : 0 ≤ t) (ω : ℝ) :
    fejer t ω - fejer t ω * kubo β ω ≤ min t (β/3) * (β * kubo β ω) := by
  have hg := kubo_mem β ω
  obtain ⟨_,_,h₁,h₂⟩ := ratio_bound (β*ω/2)
  rw [← mul_one_sub, min_mul_of_nonneg _ _ (mul_nonneg hb hg.1)]
  refine le_min ((mul_le_mul_of_nonneg_left h₁ (fejer_nonneg t ω)).trans ?_)
    ((mul_le_mul_of_nonneg_left h₂ (fejer_nonneg t ω)).trans ?_)
  · rw [abs_div,abs_mul,abs_of_nonneg hb,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    change _ * (_ / 2 * kubo β ω) ≤ _
    nlinarith [mul_le_mul_of_nonneg_right (fejer_linear ht ω) (mul_nonneg hb hg.1)]
  · change _ * (_ / 3 * kubo β ω) ≤ _
    nlinarith [mul_le_mul_of_nonneg_right (fejer_quad t ω) (mul_nonneg (sq_nonneg β) hg.1)]

theorem Bounded.comparison (h : Bounded X β J) (hb : 0 ≤ β) (ht : 0 ≤ t) (k : ℝ) :
    X.variance k t - switched X β k t ≤ J * min t (β/3) := by
  rw [Spectrum.variance,switched,← integral_sub (X.fejer_integrable _ _)
    (switched_integrable X β k t)]
  have hi := ((kubo_integrable β (X.I k)).const_mul β).const_mul (min t (β/3))
  refine (integral_mono ((X.fejer_integrable k t).sub (switched_integrable X β k t))
    hi (fejer_loss hb ht)).trans ?_
  rw [integral_const_mul,integral_const_mul,mul_comm J]
  exact mul_le_mul_of_nonneg_left (h k) (le_min ht (by positivity))

end Kpz.ThermalTransport.SumRule

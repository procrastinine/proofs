module

public import Quench.Thermal.Fixed

/-!
# The spatial transfer spectrum

Each spectral point consists of a nonnegative spatial decay rate and
an integer angular frequency. The congruence h−x−l ∈ 2ℤ forces the
lower gap h ≥ x when x < 1. Together with the short-distance bound
on the total Laplace transform it supplies every transfer estimate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real NNReal

namespace Quench.Thermal

abbrev Transfer := ℝ≥0 × ℤ

def transferHeat (s : ℝ) (p : Transfer) := decay s p.1

def transferWave (θ : ℝ) (z : ℂ) (p : Transfer) :=
  exp (-z * ↑(p.1:ℝ) + (θ*I) * p.2)

def spatial (ρ : Measure Transfer) (θ : ℝ) (z : ℂ) :=
  ∫ p, transferWave θ z p ∂ρ

def ClassAt (x : ℝ) (p : Transfer) : Prop :=
  ∃ n : ℤ, (p.1:ℝ) - x - p.2 = 2*n

def Phase (ρ : Measure Transfer) (x : ℝ) : Prop :=
  ∀ᵐ p ∂ρ, ClassAt x p

structure TransferGrowth (ρ : Measure Transfer) (b : ℝ) : Prop where
  integrable : ∀ s : ℝ, 0 < s → Integrable (transferHeat s) ρ
  near : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
    (∫ p, transferHeat s p ∂ρ) * s ^ b ≤ C

variable {ρ : Measure Transfer} {x b : ℝ} {p : Transfer} {z : ℂ}

theorem ClassAt.gap (h : ClassAt x p) (hx : x < 1) : x ≤ p.1 := by
  obtain ⟨n,hn⟩ := h
  let l := p.2 + 2*n
  have he : (p.1:ℝ) = x+l := by unfold l;push_cast;linarith
  have hp : 0 ≤ l := by
    by_contra! hl
    have hl' : (l:ℝ) ≤ -1 := by exact_mod_cast (show l ≤ -1 by omega)
    linarith [p.1.coe_nonneg]
  rw [he]
  exact le_add_of_nonneg_right (Int.cast_nonneg hp)

theorem transferWave_norm (θ : ℝ) (z : ℂ) (p : Transfer) :
    ‖transferWave θ z p‖ = transferHeat z.re p := by
  simp [transferWave,norm_exp,mul_re,transferHeat,decay]

theorem transferWave_measurable (θ : ℝ) (z : ℂ) : Measurable (transferWave θ z) := by
  unfold transferWave
  fun_prop

theorem transferWave_period (θ : ℝ) (z : ℂ) (p : Transfer) :
    transferWave (θ+2*π) z p = transferWave θ z p := by
  rw [transferWave,transferWave,ofReal_add,ofReal_mul,ofReal_ofNat,
    show -z * ↑(p.1:ℝ) + (↑θ+2*(π:ℂ))*I*p.2 =
      (-z * ↑(p.1:ℝ) + (θ*I)*p.2) + (p.2:ℂ)*(2*π*I) by ring,
    Complex.exp_add _ ((p.2:ℂ)*(2*π*I)),Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem ClassAt.phase (h : ClassAt x p) (θ : ℝ) (z : ℂ) :
    transferWave θ (translate π z) p =
      exp (-(↑x*(π*I))) * transferWave (θ+π) z p := by
  obtain ⟨n,hn⟩ := h
  have he : (↑(p.1:ℝ):ℂ) = (x:ℂ) + p.2 + 2*n := by
    have h' := congrArg ofReal hn
    push_cast at h'
    linear_combination h'
  rw [transferWave,transferWave,translate,ofReal_add,← Complex.exp_add]
  have hp : -(z + ↑π*I) * ↑(p.1:ℝ) + (θ*I) * p.2 =
      (-(↑x*(π*I)) + (-z * ↑(p.1:ℝ) + (↑θ+↑π)*I*p.2)) +
        (↑(-(p.2+n)):ℂ) * (2*π*I) := by
    rw [he]
    push_cast
    ring
  rw [hp,Complex.exp_add _ (↑(-(p.2+n)) * (2*π*I)),Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem Phase.spatial (h : Phase ρ x) (θ : ℝ) (z : ℂ) :
    Thermal.spatial ρ θ (translate π z) =
      exp (-(↑x*(π*I))) * Thermal.spatial ρ (θ+π) z := by
  rw [Thermal.spatial,Thermal.spatial,← integral_const_mul]
  exact integral_congr_ae (h.mono fun _ hp => hp.phase θ z)

theorem TransferGrowth.analytic (h : TransferGrowth ρ b) (θ : ℝ) (hz : 0 < z.re) :
    AnalyticAt ℂ (spatial ρ θ) z := by
  refine analytic_integral (F := transferWave θ)
    (fun w => (transferWave_measurable θ w).aestronglyMeasurable)
    (h.integrable _ (half_pos hz)) ?_
  filter_upwards [(continuous_re.tendsto z).eventually (lt_mem_nhds (half_lt_self hz))]
    with w hw
  intro p
  refine ⟨by unfold transferWave;fun_prop,?_⟩
  rw [transferWave_norm,transferHeat,transferHeat,decay,decay,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hw.le) p.1.coe_nonneg

theorem TransferGrowth.norm (h : TransferGrowth ρ b) (θ : ℝ) (hz : 0 < z.re) :
    ‖spatial ρ θ z‖ ≤ ∫ p, transferHeat z.re p ∂ρ :=
  norm_integral_le_of_norm_le (h.integrable _ hz)
    (ae_of_all _ fun p => (transferWave_norm _ _ p).le)

theorem TransferGrowth.data (h : TransferGrowth ρ b) (hp : Phase ρ x) (hx : x < 1) :
    TransferData (spatial ρ) x b := by
  refine ⟨fun θ _ hz => h.analytic θ hz,fun θ z _ => ?_,fun θ z _ => hp.spatial θ z,?_,?_⟩
  · simp only [spatial,transferWave_period]
  · obtain ⟨C,hC,he⟩ := h.near
    exact ⟨C,hC,fun θ z hz hu => (mul_le_mul_of_nonneg_right (h.norm θ hz)
      (Real.rpow_nonneg hz.le _)).trans (he _ hz hu)⟩
  have hi := h.integrable 1 one_pos
  have hm : 0 ≤ ∫ p, transferHeat 1 p ∂ρ := integral_nonneg fun _ => (decay_pos _ _).le
  refine ⟨(∫ p, transferHeat 1 p ∂ρ) * Real.exp x,by positivity,fun θ z hz => ?_⟩
  refine (mul_le_mul_of_nonneg_right (h.norm θ (zero_lt_one.trans_le hz))
    (Real.exp_pos _).le).trans ?_
  rw [← integral_mul_const,← integral_mul_const]
  refine integral_mono_ae ((h.integrable _ (zero_lt_one.trans_le hz)).mul_const _) (hi.mul_const _) ?_
  filter_upwards [hp] with p h₁
  simp only [transferHeat,decay,← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr (h₁.gap hx))]

end Quench.Thermal
end

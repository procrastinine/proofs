module

public import Quench.Thermal.Survival

/-!
# Two independent positive delays

Take the mean of the delays for the survival test and their half
difference for the spatial phase. Each thermal harmonic is a squared
modulus of a single Laplace transform at a complex argument.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped ComplexConjugate

namespace Quench.Thermal

def meanDelay (p : ℝ × ℝ) := (p.1 + p.2)/2

def shift (p : ℝ × ℝ) := (p.1 - p.2)/2

def pairTrace (α : Measure ℝ) := survival (α.prod α) meanDelay shift

def damping (κ : ℝ) (m : ℕ) (y : ℝ) : ℂ :=
  exp (-(m + (κ:ℂ)*I) * ↑(y/2))

def transform (α : Measure ℝ) (κ : ℝ) (m : ℕ) := ∫ y, damping κ m y ∂α

variable {α : Measure ℝ} [IsFiniteMeasure α]

theorem pair_delay [NullSingletonClass α] (ha : ∀ᵐ y ∂α, 0 < y) :
    DelayLaw (α.prod α) meanDelay shift := by
  refine ⟨by unfold meanDelay;fun_prop,by unfold shift;fun_prop,?_,fun a => ?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
      Measure.quasiMeasurePreserving_snd.ae ha] with p hp hq
    exact half_pos (add_pos hp hq)
  · refine (Measure.ae_prod_iff_ae_ae ?_).mpr (ae_of_all _ fun y => ?_)
    · have hm : Measurable meanDelay := by unfold meanDelay;fun_prop
      exact (measurableSet_eq_fun hm measurable_const).compl
    · have hn : ∀ᵐ z ∂α, z ≠ 2*a-y := by
        rw [ae_iff]
        simp [measure_singleton]
      filter_upwards [hn] with z hz
      change (y+z)/2 ≠ a
      exact fun h => hz (by linarith)

theorem damping_norm (κ : ℝ) (m : ℕ) (y : ℝ) :
    ‖damping κ m y‖ = decay m (y/2) := by
  simp [damping,decay,norm_exp,mul_re]

theorem damping_le_one (κ : ℝ) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    ‖damping κ m y‖ ≤ 1 := by
  rw [damping_norm,decay,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (half_pos hy).le

theorem damping_integrable (ha : ∀ᵐ y ∂α, 0 < y) (κ : ℝ) (m : ℕ) :
    Integrable (damping κ m) α := by
  refine (integrable_const (1:ℝ)).mono' (by unfold damping;fun_prop) ?_
  filter_upwards [ha] with y hy
  exact damping_le_one κ m hy

theorem damping_product (κ : ℝ) (m : ℕ) (p : ℝ × ℝ) :
    (damping κ m p.1 * conj (damping κ m p.2)).re =
      decay m (meanDelay p) * Real.cos (κ * shift p) := by
  rw [damping,damping,← exp_conj,← Complex.exp_add,exp_re]
  simp only [neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,I_re,I_im,add_re,natCast_re,
    conj_re,add_im,neg_im,mul_im,natCast_im,zero_add,add_zero,mul_one,conj_im]
  unfold decay meanDelay shift
  rw [← Real.cos_neg (κ * ((p.1-p.2)/2))]
  congr 2 <;> ring

theorem pair_harmonic (ha : ∀ᵐ y ∂α, 0 < y) (κ : ℝ) (m : ℕ) :
    mixed (α.prod α) meanDelay shift κ m = ‖transform α κ m‖^2 := by
  have hi : Integrable (fun y => conj (damping κ m y)) α := by
    refine (integrable_const (1:ℝ)).mono' (by unfold damping;fun_prop) ?_
    filter_upwards [ha] with y hy
    rw [norm_conj]
    exact damping_le_one κ m hy
  have hr := integral_re ((damping_integrable ha κ m).mul_prod hi)
  rw [integral_prod_mul (damping κ m) (fun y => conj (damping κ m y))] at hr
  simp only [RCLike.re_to_complex,damping_product,integral_conj,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,ofReal_re] at hr
  exact hr

theorem pair_criterion [NullSingletonClass α] (ha : ∀ᵐ y ∂α, 0 < y)
    (σ : ℕ → ℝ → FiniteMeasure ℝ) :
    (∀ (k : ℕ → ℝ) (κ : ℝ), Tendsto k atTop (𝓝 κ) → ∀ m,
      Tendsto (fun i => coefficient (equilibrium (σ i (k i))) m) atTop
        (𝓝 (‖transform α κ m‖^2))) ↔
      LocallyUniform (fun i y => cosine (σ i y.1) y.2) (pairTrace α) := by
  simpa only [pair_harmonic ha,pairTrace] using (pair_delay ha).criterion σ

end Quench.Thermal
end

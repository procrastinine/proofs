import Kpz.ModeExclusion.GaugeCarrier

/-!
# An undamped space-time phase in the joint spectral representation

The marginal of the joint rows is enough to compute the phase cost,
even at nonintegral spatial displacements. We first integrate in the
frequency variable, where the singular denominator is constant.
-/

noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {N x t Z : ℝ} {G : ℝ → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]

open Kpz.Profile.UniformColour.Certificate.Clock

def loss (J : JointRows hS q Q κ) (N x t : ℝ) (w : ℝ × Ω) :=
  (1-cos (t*(N^3*J.ω w)+x*N^2*w.1))/Dk w.1^2

omit [IsMarkovKernel κ] in
lemma loss_nonneg (J : JointRows hS q Q κ) (N x t : ℝ) (w : ℝ × Ω) :
    0 ≤ loss J N x t w := div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sq_nonneg _)

omit [IsMarkovKernel κ] in
lemma loss_fibre (J : JointRows hS q Q κ)
    (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (N x t : ℝ) :
    ∀ᵐ k ∂brillouin, (∫ z, loss J N x t (k,z) ∂κ k) =
      (1 - cos (x*N^2*k) * chargeCos q k (t*N^3)) / Dk k^2 := by
  filter_upwards [J.marginal] with k hk
  have hm : Measurable (fun z => J.ω (k,z)) := J.frequency.comp measurable_prodMk_left
  have he := phase_conditioned hh h₀ ht N (-x) t k
  rw [← hk,integral_map hm.aemeasurable (by fun_prop),
    show (-x)*N^2*k = -(x*N^2*k) by ring,cos_neg] at he
  have hx (z : Ω) :
      t*(N^3*J.ω (k,z))+x*N^2*k = (-x)*(-(N^2)*k)+t*(N^3*J.ω (k,z)) := by ring
  simp only [loss,hx,integral_div]
  exact congrArg (fun y => y / Dk k^2) he

lemma loss_integral (J : JointRows hS q Q κ)
    (hd : 2 ≤ d) (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (N x t : ℝ) :
    Integrable (loss J N x t) (brillouin ⊗ₘ κ) ∧
    (∫ w, loss J N x t w ∂brillouin ⊗ₘ κ) / N^2 = phaseMean q N x t := by
  have hm : Measurable (loss J N x t) := by
    have := J.frequency
    unfold loss Dk
    fun_prop
  have he := loss_fibre J hh h₀ ht N x t
  have hi : Integrable (loss J N x t) (brillouin ⊗ₘ κ) := by
    refine (Measure.integrable_compProd_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards with k
      have hk : Measurable (fun z => J.ω (k,z)) := J.frequency.comp measurable_prodMk_left
      exact ((integrable_const (μ:=κ k) (1:ℝ)).sub
        (cosine_integrable (μ:=κ k) (f:=fun z => t*(N^3*J.ω (k,z))+x*N^2*k) (by fun_prop))).div_const (Dk k^2)
    · refine (phase_integrable hd hh h₀ ht (x*N^2) (t*N^3)).congr ?_
      filter_upwards [he] with k hk
      simp only [Real.norm_of_nonneg (loss_nonneg J N x t _),hk]
  refine ⟨hi,?_⟩
  rw [Measure.integral_compProd hi,phaseMean,integral_congr_ae he]

end Kpz.Profile.Gauge.Shear

module

public import Kpz.Profile.WaveSquareVariation

/-!
# The scalar trace and its Hilbert--Schmidt kernel

A pair of matrix arguments contributes four first variations. Their
variance bound can be established on the limiting law or passed to
it from finite products. Integrating the squared quotient on the two
circles then gives the variance used in the deterministic comparison.
-/

@[expose] public section

noncomputable section

open Real Set Metric MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure Ω} {Y : Ω → E} {L n l : ℝ} {m : ℕ} {W : ℂ → Ω → Operator m}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K Z : Schur.Op H}

/-- A direct variance estimate uses only the second moment at the
second argument. This permits different probability spaces for
approximating finite products and the final law. -/
def Variation.Estimate (μ : Measure Ω) (W : ℂ → Ω → Operator m) (l L : ℝ) (a b : ℂ)
    (z : Lp ℂ 2 μ) : Prop :=
  Variation.Gaussian μ W l L a b z ∨
    (10^27 ≤ L → L^9 ≤ m → 0 ≤ l → l ≤ L →
      Integrable (lengthOn W b) μ → (∫ ω, lengthOn W b ω ∂μ) ≤ 10^4 * L * log L →
      ‖z‖^2 ≤ scalarVariance L m)

theorem Variation.Estimate.variance [IsProbabilityMeasure μ] {a b : ℂ} {z : Lp ℂ 2 μ}
    (h : Variation.Estimate μ W l L a b z)
    (o : Observation μ W l K Z) (hL : 10^27 ≤ L) (hm : L^9 ≤ m)
    (hl₀ : 0 ≤ l) (hl₁ : l ≤ L) (hk : ‖K‖ ≤ 2) (hu : ‖Z‖ ≤ 1)
    (ha : |a.im| ≤ thickness L) (hb : |b.im| ≤ thickness L) :
    ‖z‖^2 ≤ scalarVariance L m := by
  rcases h with h|h
  · exact h.variance o hL hm hl₀ hl₁ hk hu ha hb
  obtain ⟨hi,hs⟩ := o.second hL hm hl₀ hl₁ hk hu hb
  exact h hL hm hl₀ hl₁ hi hs

/-- The scalar random kernel is parametrized by the first angle and
the increment to the second angle. The identity for its energy is the
Hilbert--Schmidt integral with normalized measure on each circle. -/
structure Fluctuation (Y : Ω → E) (μ : Measure Ω) (W : ℂ → Ω → Operator m)
    (l L : ℝ) : Prop where
  integrable : Integrable Y μ
  zero : ∫ ω, Y ω ∂μ = 0
  square : Integrable (fun ω => ‖Y ω‖^2) μ
  representation : ∃ h : ℝ → ℂ → Lp ℂ 2 μ,
    (∀ a, |a| ≤ π → DifferentiableOn ℂ (h a) (ball 0 (thickness L)) ∧
      ∀ z, |z.im| ≤ thickness L →
        (∀ᵐ ω ∂μ, h a z ω =
          normalized ((W (spectral 1 a) ω)⁻¹ * W (spectral 1 (a+z)) ω) -
            angularMean μ W (a,a+z)) ∧
        Variation.Estimate μ W l L a (a+z) (h a z)) ∧
    (2*π)^2 * (∫ ω, ‖Y ω‖^2 ∂μ) =
      ∫ a in Ioc (-π) π, ∫ t in Ioc (-π) π, Angular.energy (h a) t

private lemma scalar_price (hl : 1 < L) (hn : L^9 ≤ n) :
    2*π * (2*π^2 * scalarVariance L n * ((thickness L)⁻¹ * π)) ≤
      (2*π)^2 * forcing L n := by
  have hg := Real.log_pos hl
  have hl' := zero_lt_one.trans hl
  have hn' := (pow_pos hl' _).trans_le hn
  unfold thickness scalarVariance forcing
  rw [inv_inv]
  field_simp
  nlinarith only [pi_pos,pi_lt_four]

theorem Fluctuation.centered [IsProbabilityMeasure μ] (h : Fluctuation Y μ W l L)
    (o : Observation μ W l K Z) (hL : 10^27 ≤ L) (hm : L^9 ≤ m)
    (hl₀ : 0 ≤ l) (hl₁ : l ≤ L) (hk : ‖K‖ ≤ 2) (hu : ‖Z‖ ≤ 1) :
    HilbertIdeal.Centered Y μ (forcing L m) := by
  refine ⟨h.integrable,h.zero,h.square,?_⟩
  obtain ⟨f,hf,he⟩ := h.representation
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have hg := Real.log_pos hl
  have hl' := zero_lt_one.trans hl
  have hs : 0 < thickness L := by unfold thickness; positivity
  have hv : 0 ≤ scalarVariance L m := by unfold scalarVariance; positivity
  apply le_of_mul_le_mul_left _ (show 0 < (2*π)^2 by positivity)
  rw [he]
  let C := 2*π^2 * scalarVariance L m * ((thickness L)⁻¹ * π)
  have hi : IntegrableOn (fun _ => C) (Ioc (-π) π) :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  refine le_trans (integral_mono_of_nonneg ?_ hi ?_) ?_
  · exact Filter.Eventually.of_forall fun a => integral_nonneg fun t => sq_nonneg _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    obtain ⟨hd,hg⟩ := hf a (abs_le.mpr ⟨ha.1.le,ha.2⟩)
    have hpm : 0 < m := by exact_mod_cast (pow_pos hl' _).trans_le hm
    have h₀ : f a 0 = 0 := by
      apply Lp.ext
      filter_upwards [(hg 0 (by simpa using hs.le)).1,o.diagonal hpm a,
        Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=μ)] with ω hw hx he
      simpa using hw.trans (by simpa using hx.trans he.symm)
    have hw (z : ℂ) (hz : |z.im| ≤ thickness L) : ‖f a z‖^2 ≤ scalarVariance L m :=
      (hg z hz).2.variance o hL hm hl₀ hl₁ hk hu (by simpa using hs.le) (by simpa using hz)
    apply Angular.integrated _ hs hv
    refine ⟨h₀,hd,fun z hz => hw z ?_,fun t _ => hw t ?_⟩
    · exact (Complex.abs_im_le_norm z).trans (by simpa using (mem_ball.mp hz).le)
    · simpa using hs.le
  · rw [setIntegral_const,Real.volume_real_Ioc_of_le (neg_le_self pi_pos.le),
      smul_eq_mul,sub_neg_eq_add,← two_mul]
    exact scalar_price hl hm

end Kpz.Profile.UniformColour.Certificate.Square

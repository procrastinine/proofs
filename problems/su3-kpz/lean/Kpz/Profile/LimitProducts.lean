import Kpz.Profile.LimitEnsemble
import Kpz.Profile.LimitComparison

/-!
# Finite products imply phase comparison

The two lists may be sampled on one probability space by retaining or
discarding marks in each product. Outside the exceptional set only a
polynomial loss in the number of marks and the inverse rapidity separation
is needed. The comparison exponent is then chosen independently of the
spatial and temporal arguments.
-/
noncomputable section
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ProbabilityTheory
namespace Kpz.Profile

open Kpz.Fibre Kpz.Setting Kpz.Rows Kpz.Transport Kpz.ZeroMomentum

/-- Data at a single scale. The marks include all auxiliary randomness
used to match the lists. An omitted quantum mark has eigenvalue one.
The classical functional is evaluated on the same marked list. -/
structure MatchedProducts (X Ω : Type*) [MeasurableSpace X] [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] (q : Matrix (Fin d) (Fin d) ℂ) (Ψ : ℝ → ℝ → ℝ → ℝ)
    (a : ℕ) (C N ε R x t : ℝ) where
  r : ℝ≥0
  ν : ProbabilityMeasure X
  κ : Kernel ℝ Ω
  markov : IsMarkovKernel κ
  F : ℝ × Ω → X → ℂ
  Z : ℝ × Ω → PhaseState
  v : X → ℝ
  unmatched : Set X
  J : Sample X → ℝ
  row : RowBound N C κ F
  phase : PhaseCoordinates r ν κ F Z x t
  moments : letI := markov
            ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) →
              PhaseMoments q C N ε x t k (phaseLaw κ Z k)
  marks : MarkBounds r ν v unmatched N R (C*((1+|x|+|t|)/ε)^a)
  classical_measurable : AEMeasurable J (sampleLaw r ν)
  classical_size : ∀ᵐ s ∂sampleLaw r ν, |J s| ≤ C*(1+(s.1:ℝ))^2
  classical_law : Ψ ε x t = ∫ s, J s ∂sampleLaw r ν

/-- A polynomial error estimate on the matched products with separated
rapidities. The powers p and b record the dependence on the number of
labels and the inverse rapidity separation. -/
structure ProductData (X Ω : Type*) [MeasurableSpace X] [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] (q : Matrix (Fin d) (Fin d) ℂ) (Ψ : ℝ → ℝ → ℝ → ℝ)
    (a b p : ℕ) (c C N ε R x t : ℝ)
    extends MatchedProducts X Ω q Ψ a C N ε R x t where
  separated : ∀ᵐ s ∂sampleLaw r ν, s ∉ excludedMarks v unmatched R →
    |quantumCost N κ F s - J s| ≤ C*(1+(s.1:ℝ))^p*R^b*N^(-c)

/-- Uniform finite-scale estimates. Neither a limit nor a relation
between phase averages at different scales is assumed. -/
def ProductComparison (X Ω : Type*) [MeasurableSpace X] [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] (q : Matrix (Fin d) (Fin d) ℂ) (Ψ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (a b p : ℕ) (c C : ℝ), 0 < c ∧ 1 ≤ C ∧
    ∀ᶠ N : ℝ in atTop, ∀ ε R : ℝ, 0 < ε → ε < 1/4 → 4/ε ≤ R → R ≤ N/2 →
      ∀ x t : ℝ, Nonempty (ProductData X Ω q Ψ a b p c C N ε R x t)

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {Ψ : ℝ → ℝ → ℝ → ℝ}
variable {a b p : ℕ} {c C N ε R x t δ : ℝ}

def listConstant (p : ℕ) (C : ℝ) : ℝ :=
  C * (momentConstant (p+4) + 3) * (2*C)^(p+4)

/-- Averaging the finite-list estimates at R = N^δ yields a bound with
rate N^(-δ/2) and an explicit polynomial degree in the cutoff. -/
theorem ProductData.classical_error (h : ProductData X Ω q Ψ a b p c C N ε (N^δ) x t)
    (hC : 1 ≤ C) (hn : 1 ≤ N) (hε : 0 < ε) (hu : ε ≤ 1)
    (hR : 1 ≤ N^δ) (hRN : N^δ ≤ N/2) (hδ : (N^δ)^b*N^(-c) ≤ (N^(δ/2))⁻¹) :
    |(∫ s, quantumCost N h.κ h.F s ∂sampleLaw h.r h.ν) - Ψ ε x t| ≤
      listConstant p C * ((1+|x|+|t|)/ε)^(a*(p+4)) * N^(-(δ/2)) := by
  let _ := h.markov
  let U := (1+|x|+|t|)/ε
  have hN := zero_lt_one.trans_le hn
  have hc := zero_lt_one.trans_le hC
  have hU : 1 ≤ U := (one_le_div hε).mpr (by linarith [abs_nonneg x,abs_nonneg t])
  have hD : 1 ≤ C*U^a := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hU)
  have hM : 0 ≤ momentConstant (p+4) := by unfold momentConstant; positivity
  have hgood : ∀ᵐ s ∂sampleLaw h.r h.ν, s ∉ excludedMarks h.v h.unmatched (N^δ) →
      |quantumCost N h.κ h.F s - h.J s| ≤ C*(1+(s.1:ℝ))^p/N^(δ/2) := by
    filter_upwards [h.separated] with s hs hx
    apply (hs hx).trans
    rw [mul_assoc _ ((N^δ)^b),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hδ (by positivity)
  rw [h.classical_law]
  refine (h.marks.average (zero_lt_one.trans_le hR) (by linarith) hD
    (H := N^(δ/2)) (by positivity)
    (by rw [← Real.rpow_mul_natCast hN.le]; norm_num)
    hc (h.row.quantum_integrable _ _).aemeasurable h.classical_measurable
    (.of_forall (h.row.cost_le hN hc)) h.classical_size hgood).trans ?_
  change C/N^(δ/2) * _ * (1+C*U^a)^(p+4) ≤ listConstant p C * U^(a*(p+4))*_
  calc
    _ ≤ C/N^(δ/2) * (momentConstant (p+4)+3) * (2*C*U^a)^(p+4) := by
      have : 0 < U := zero_lt_one.trans_le hU
      gcongr
      linarith
    _ = _ := by
      rw [mul_pow (2*C), pow_mul, Real.rpow_neg hN.le]
      unfold listConstant
      ring

theorem ProductComparison.phaseComparison (h : ProductComparison X Ω q Ψ) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) : PhaseComparison (phaseMean q) Ψ := by
  obtain ⟨a,b,p,c,C,hc,hC,hr⟩ := h
  obtain ⟨δ,hδ,_,hscale⟩ := separation_exponent hc b
  let D := max (21*(3+2*C)) (listConstant p C)
  have hD : 0 < D := lt_of_lt_of_le (by linarith : 0 < 21*(3+2*C)) (le_max_left _ _)
  refine ⟨a*(p+4),δ,δ/2,D,hδ,by positivity,hD,?_⟩
  filter_upwards [hr,hscale,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (exp 1)]
    with N hs hscale' hn hel
  intro ε K hε hu hl hK hK' x t
  have hN := zero_lt_one.trans_le hn
  have hK₀ := zero_lt_one.trans_le hK
  have he : 4/ε ≤ N^δ := by
    rw [Real.rpow_neg hN.le, ← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hl
    rw [div_le_iff₀ hε,mul_comm (N^δ)]
    exact hl
  obtain ⟨hR,hRN,hb⟩ := hscale'
  obtain ⟨w⟩ := hs ε (N^δ) hε hu he hRN x t
  let _ := w.markov
  have hlog : 1 ≤ log (2*N) := (le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have hlog' := zero_lt_one.trans_le hlog
  have hc' := zero_lt_one.trans_le hC
  have hε' : ε ≤ 1 := by linarith
  have h₁ := w.phase.physical_error w.row hd hH h0 htr hc' hn hε hε' hlog hK hK' w.moments
  have h₂ := w.classical_error hC hn hε hε' hR hRN hb
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (by positivity)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

end Kpz.Profile

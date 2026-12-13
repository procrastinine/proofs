module

public import Mbl.Retention.Blocks

/-!
# Transfer and memory for a joint measurement law

Let X be the transfers at k+1 equally spaced cuts. The continuity
identity gives the change of the intervening block measurements Y.
The measure may include both the choice of disorder and the time of
the second measurement.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Mbl.Retention

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k n : ℕ} {M D R K B : ℝ} {X : Fin (k+1) → Ω → ℝ} {Y Y' : Fin k → Ω → ℝ}
    {p : ℝ → ℝ}

/-- The initial and final block charges use the same variance units as
the transfers. The input M bounds the mean of the correlations over
all ordered pairs of sites in each block after averaging over time
and disorder. -/
theorem bound
    (hk : 0 < k) (hn : 0 < n) (hD : 0 ≤ D) (hB : 1 ≤ B)
    (hRK : max 1 R ≤ K) (hK : K ≤ R + 2*B*√(n : ℝ))
    (hX : ∀ i, Measurable (X i))
    (hstationary : ∀ i r, μ.real {ω | |X i ω| ≤ r} = p r)
    (hflow : ∀ᵐ ω ∂μ, ∀ j : Fin k, Y' j ω - Y j ω = X j.succ ω - X j.castSucc ω)
    (hy : ∀ j, MemLp (Y j) 2 μ) (hz : ∀ j, MemLp (Y' j) 2 μ)
    (hy2 : ∀ j, ∫ ω, (Y j ω)^2 ∂μ = n)
    (hz2 : ∀ j, ∫ ω, (Y' j ω)^2 ∂μ = n)
    (hc : ∀ j, ∫ ω, Y j ω * Y' j ω ∂μ ≤ (n : ℝ)^2*M)
    (hfi : Integrable (fun ω => (fluctuation n Y ω)^2) μ)
    (hv : ∫ ω, (fluctuation n Y ω)^2 ∂μ ≤ D^2*k*(n : ℝ)^2)
    (hint : ∀ j : Fin k, Integrable (fun ω => (X j.succ ω - X 0 ω)^2) μ)
    (hchange : ∀ j : Fin k, ∫ ω, (X j.succ ω - X 0 ω)^2 ∂μ ≤ 4*k*n) :
    p R ≤ (1 + n*M) / 2 + D / √(k : ℝ) + 2*K / √(n : ℝ)
      + k * (p (R + 2*B*√(n : ℝ)) - p K + k / B^2) := by
  have hs : ∀ᵐ ω ∂μ, ω ∈ allSmall X K → ∀ j, |Y' j ω - Y j ω| ≤ 2*K := by
    filter_upwards [hflow] with ω hω
    intro ha j
    rw [hω j, two_mul]
    exact (abs_sub _ _).trans (add_le_add (ha _) (ha _))
  have ha := small_changes hk hn (zero_le_one.trans ((le_max_left _ _).trans hRK))
    hD (measurableSet_allSmall hX K) hs hy hz hy2 hz2 hc hfi hv
  exact (first_cut hn (zero_lt_one.trans_le hB) ((le_max_right _ _).trans hRK)
    hK hX hstationary hint hchange).trans (add_le_add ha le_rfl)

end Mbl.Retention

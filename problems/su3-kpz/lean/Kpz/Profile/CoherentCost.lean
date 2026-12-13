import Kpz.Profile.CoherentProduct

/-!
# The finite trace cost of a pair of lists

The endpoint charges include their scale normalization. A second
moment comparison for each list and a mixed moment comparison through
the scattering unitary suffice to estimate the pooled cost.
-/

noncomputable section

open Matrix Kpz.Rows.Gate

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι]

/-- Real trace combination obtained by polarizing the spectral cost. -/
def traceCost (U A H : Matrix ι ι ℂ) : ℝ :=
  ((tauA (A * A)).re + (tauA (H * H)).re - 2 * (tauA (Uᴴ * A * U * H)).re) / 2

lemma traceCost_error {U A H : Matrix ι ι ℂ} {a b c ε : ℝ}
    (ha : ‖tauA (A * A) - (a : ℂ)‖ ≤ ε)
    (hb : ‖tauA (H * H) - (b : ℂ)‖ ≤ ε)
    (hc : ‖tauA (Uᴴ * A * U * H) - (c : ℂ)‖ ≤ ε) :
    |traceCost U A H - (a + b - 2 * c) / 2| ≤ 2 * ε := by
  have h {z : ℂ} {r : ℝ} (hz : ‖z - (r : ℂ)‖ ≤ ε) :
      -ε ≤ z.re - r ∧ z.re - r ≤ ε := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      abs_le.mp ((Complex.abs_re_le_norm _).trans hz)
  unfold traceCost
  obtain ⟨h₁, h₂⟩ := h ha
  obtain ⟨h₃, h₄⟩ := h hb
  obtain ⟨h₅, h₆⟩ := h hc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Kpz.Profile.Scatter

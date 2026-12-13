import Kpz.Profile.WaveUniformCost

/-!
# Tests of the spectral law by finite lists of lines

For each line we use the phase at its width and rapidity. A single
traceless probe compares products of phases with the reordering of
independent Haar lines, and the one-probe identity converts this
comparison into a covariance of matrix currents.
-/

noncomputable section

open MeasureTheory Matrix Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]

def signal {ι : Type} (F : Ω → ℝ × ℝ → ℂ) (s : ι → RowLabel) (L : List ι) (y : Ω) :=
  (L.map (fun i => F y ((s i).r,(s i).v))).prod

def Classical (μ : Measure Ω) (F : Ω → ℝ × ℝ → ℂ) (Q : SquareMatrix n) : Prop :=
  ∀ (m : ℕ) (s : Fin m → RowLabel) (L M : List (Fin m)),
    (L ++ M).Nodup → Function.Injective (fun i => (s i).v) → (∀ i, (s i).r ≤ 1) →
    ∀ {T : (Fin m → Plane (Fin n)) → Fin m → Plane (Fin n)},
      Reorders s (L ++ M) (M ++ L) T →
      Integrable (fun y => ‖signal F s L y - signal F s M y‖^2) μ ∧
      (∫ y, ‖signal F s L y - signal F s M y‖^2 ∂μ) =
        2 * classicalCost (fun _ => lineLaw n) s Q L M T

variable {μ : Measure Ω} {F : Ω → ℝ × ℝ → ℂ} {Q : SquareMatrix n}

theorem Classical.cost (h : Classical μ F Q) (hn : 1 < n)
    (hq : Q.IsHermitian) (hz : trace Q = 0) (hm : trace (Q*Q) = n)
    {m : ℕ} {s : Fin m → RowLabel} {L M : List (Fin m)} (D : Rectangle n s L M)
    (hs : Function.Injective (fun i => (s i).v)) (hw : ∀ i, (s i).r ≤ 1) :
    Integrable (fun y => ‖signal F s L y - signal F s M y‖^2) μ ∧
    (∫ y, ‖signal F s L y - signal F s M y‖^2 ∂μ) =
      duration n s L + duration n s M - 2 * D.covariance := by
  have hsep : Separated s (L ++ M) := D.distinct.imp (fun hij e => hij (hs e))
  obtain ⟨hi,he⟩ := h _ _ _ _ D.distinct hs hw D.order
  exact ⟨hi,he.trans (D.cost hn hsep hq hz hm)⟩

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne

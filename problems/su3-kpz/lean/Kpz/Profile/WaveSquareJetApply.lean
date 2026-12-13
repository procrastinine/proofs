import Kpz.Profile.WaveSquareJetVariance
import Kpz.Profile.WaveSquareUnitEdge

/-!
# A scalar variance bound for one fresh unit edge

Only the new edge has to be independent of the three matrix factors.
The factors themselves may be jointly distributed.
-/

noncomputable section

open MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk

theorem variance_jet (n : ℕ) [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V A B : Ω → Operator n} {L : ℝ}
    (hL : 10^27 ≤ L) (_hn : L^9 ≤ n)
    (mv : ∀ i j, Measurable (fun w => V w i j))
    (ma : ∀ i j, Measurable (fun w => A w i j))
    (mb : ∀ i j, Measurable (fun w => B w i j))
    (hv : High μ L (extreme ∘ V)) (ha : High μ L (extreme ∘ A)) (hb : High μ L (extreme ∘ B))
    (hi : Integrable (fun w => direction (B w)) μ)
    (hs : (∫ w, direction (B w) ∂μ) ≤ 10^4 * L * Real.log L) :
    let F := fun p : Table.Edge n × Ω =>
      ‖normalized (B p.2 * (A p.2)⁻¹ * V p.2 * Table.jet p.1 * (V p.2)⁻¹)‖^2
    Integrable F ((axisLaw n 1).prod μ) ∧
      (∫ p, F p ∂(axisLaw n 1).prod μ) ≤ (Variation.scale L n)^2 := by
  have hc {M : Ω → Operator n} (h : ∀ i j, Measurable (fun w => M w i j)) :
      Rotation.Coefficients M :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => h i j
  exact Variation.cyclic (axis_increment n) hL (hc mv) (hc ma) (hc mb) hv ha hb hi hs

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

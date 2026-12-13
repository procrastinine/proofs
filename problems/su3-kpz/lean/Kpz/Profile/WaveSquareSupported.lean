import Kpz.Profile.WaveSquareCrossing
import Kpz.Profile.WaveSquareSupport

/-!
# The support of the limiting square

The relation between the four edges survives every convergent sequence
of samples. By the portmanteau theorem the limiting probability is
supported on entire determinant-one factors satisfying this relation.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory Kpz.Profile.Scatter
open scoped Topology ENNReal ComplexConjugate Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Mesh

open Square Square.Disk

variable {n : ℕ} [NeZero n] {u x : ℝ} (m : Mesh n u x)

def lines (j : ℕ) (p : m.Sample j) := ∀ o i, IsLine (m.source j o p i)

lemma lines_ae (j : ℕ) : ∀ᵐ p ∂ArrayLaw n (Fin (m.P j).count), m.lines j p :=
  ae_all_iff.mpr (fun o => (m.source_preserving j o).quasiMeasurePreserving.ae array_lines)

variable {A : Table n} {φ : ℕ → ℕ} {p : ∀ j, m.Sample (φ j)}

theorem entire_limit (hφ : Tendsto φ atTop atTop)
    (ht : Tendsto (fun j => m.snapshot (φ j) (p j)) atTop (𝓝 A)) :
    A.Entire := by
  rintro ⟨e,o,a,c⟩ z
  let R := ‖z‖ + 1
  have hz : z ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr (by unfold R; linarith)
  refine ((Table.tendsto ht (e,o,a,c)).tendstoLocallyUniformlyOn.differentiableOn ?_
    isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
  filter_upwards [hφ.eventually (Rail.reach_large R)] with j hj
  intro w hw
  have he := m.fine (φ j) e
  have hh : ‖w‖ ≤ Rail.reach (φ j) := ((mem_ball_zero_iff.mp hw).trans hj).le
  refine (he.analytic (m.source (φ j) o (p j)) a c (hh.trans
    (by linarith [Rail.reach_pos (φ j)]))).differentiableWithinAt.congr ?_
      (he.inside _ a c hh)
  exact fun v hv => he.inside _ a c (((mem_ball_zero_iff.mp hv).trans hj).le)

theorem factorization_limit (hφ : Tendsto φ atTop atTop)
    (hp : ∀ j, m.lines (φ j) (p j))
    (ht : Tendsto (fun j => m.snapshot (φ j) (p j)) atTop (𝓝 A)) :
    A.Factorization := by
  have hh := m.entire_limit hφ ht
  refine ⟨hh,?_,?_,?_,?_⟩
  · intro e o
    refine (isClosed_eq (Table.continuous_at e o 0) continuous_const).mem_of_tendsto ht
      (Eventually.of_forall fun j => ?_)
    change (m.snapshot _ _).read e o 0 = 1
    rw [m.snapshot_read _ _ e o (by rw [norm_zero]; exact (Rail.reach_pos _).le),
      Rail.zero]
  · intro e o z
    refine (isClosed_eq ((Table.continuous_at e o (conj z)).matrix_conjTranspose.matrix_mul
      (Table.continuous_at e o z)) continuous_const).mem_of_tendsto ht ?_
    filter_upwards [hφ.eventually (Rail.reach_large ‖z‖)] with j hj
    change ((m.snapshot (φ j) (p j)).read e o (conj z))ᴴ *
      (m.snapshot (φ j) (p j)).read e o z = 1
    rw [m.snapshot_read _ _ e o (by rw [Complex.norm_conj]; exact hj.le),
      m.snapshot_read _ _ e o hj.le]
    exact Rail.reflect ((m.fine (φ j) e).disk (show Rail.reach (φ j) ≤ _ by
      linarith [Rail.reach_pos (φ j)])) (hp j o) hj.le
  · intro e o z
    refine (isClosed_eq (Table.continuous_at e o z).matrix_det
      continuous_const).mem_of_tendsto ht ?_
    filter_upwards [hφ.eventually (Rail.reach_large ‖z‖)] with j hj
    rw [m.snapshot_read _ _ e o hj.le]
    exact Rail.determinant (hp j o) _ _ _ _
  · intro z hz
    refine hh.continue_balance ?_ hz
    filter_upwards [ball_mem_nhds (0:ℂ) (show 0 < (1:ℝ)/4 by norm_num)] with w hw
    refine (isClosed_eq
      ((Table.continuous_at false false w).matrix_mul (Table.continuous_at true false
        (localize 1 w))) ((Table.continuous_at true true (localize 1 w)).matrix_mul
        (Table.continuous_at false true w))).mem_of_tendsto ht ?_
    filter_upwards [hφ.eventually (Rail.reach_large (1/2))] with j hj
    exact m.crossing hj.le (p j) (mem_ball_zero_iff.mp hw).le

theorem factorization_ae {ν : ProbabilityMeasure (Table n)}
    (hφ : Tendsto φ atTop atTop) (ht : Tendsto (m.law ∘ φ) atTop (𝓝 ν)) :
    ∀ᵐ A ∂(ν : Measure (Table n)), A.Factorization := by
  filter_upwards [Disk.supported ht (fun j => m.physical (φ j))
    (g := fun j => m.lines (φ j)) (fun j => m.lines_ae (φ j))] with A hA
  obtain ⟨ψ,hψ,p,hp,h⟩ := hA
  exact m.factorization_limit (φ := φ ∘ ψ) (p := p) (hφ.comp hψ) hp h

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Mesh

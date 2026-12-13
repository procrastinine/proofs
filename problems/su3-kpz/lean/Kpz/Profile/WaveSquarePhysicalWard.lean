import Kpz.Profile.WaveSquareAxisSpin
import Kpz.Profile.WaveSquarePhysicalCurve
import Kpz.Profile.WaveSquareAveragedProjection

/-!
# The rotation identities for the physical law

For each nonnegative side length the law obtained from the finite
products satisfies the rotation identity, including its full matrix
version. The two averaged leading increments therefore reduce to the
Schur flow and the finite-colour correction.
-/

noncomputable section

open Matrix MeasureTheory
open scoped ComplexConjugate Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Circle Schur Square.Disk

variable (n : ℕ) [NeZero n] {t : ℝ} {B : Op Space}

abbrev distributionAt (n : ℕ) [NeZero n] (t : ℝ) := (law n t : Measure (Table n))

def fluctuation (t : ℝ) (A : Table n) := residual (regular n t) A

lemma measurable_direction (t : ℝ) (z : ℂ) :
    AEStronglyMeasurable (lengthOn (Table.loop 1) z) (distributionAt n t) := by
  have hc := Table.loop_continuous (n:=n) 1 (spectral 1 z)
  have he : Continuous (lengthOn (Table.loop (n:=n) 1) z) :=
    Complex.continuous_re.comp (continuous_const.mul
      (hc.matrix_conjTranspose.matrix_mul hc).matrix_trace)
  exact he.aestronglyMeasurable

lemma physical_inverse (ht : 0 ≤ t) (z : ℂ) :
    ∀ᵐ A ∂distributionAt n t,
      (Table.loop 1 (spectral 1 z) A)⁻¹ * Table.loop 1 (spectral 1 z) A = 1 :=
  (square n ht).factored.mono fun _ hA => hA.unit 1 _

lemma physical_reality (ht : 0 ≤ t) (z : ℂ) :
    ∀ᵐ A ∂distributionAt n t, (Table.loop 1 (spectral 1 (-conj z)) A)⁻¹ =
      star (Table.loop 1 (spectral 1 z) A) := by
  have he : conj (spectral 1 (-conj z)) = spectral 1 z := by
    simp only [spectral,map_neg,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
      starRingEnd_self_apply,neg_mul,mul_neg,neg_neg]
  filter_upwards [(square n ht).factored] with A hA
  rw [← hA.star_loop,he,Matrix.star_eq_conjTranspose]

theorem centered (ht : 0 ≤ t) :
    Integrable (fluctuation n t) (distributionAt n t) ∧
    (∫ A, fluctuation n t A ∂distributionAt n t) = 0 ∧
    Integrable (fun A => ‖fluctuation n t A‖^2) (distributionAt n t) := by
  have ha := (square n ht).factored
  have hb := (square n ht).local_bound (fun _ => ht)
  refine ⟨residual_integrable hb ha _,?_,residual_square hb ha _⟩
  unfold fluctuation
  rw [regular_of_nonneg n ht]
  exact residual_mean hb ha

variable (hk : ∀ i : ℤ, B (basis i) = if 0 ≤ i then basis i else -(basis i))

include hk

theorem involution (ht : 0 ≤ t) :
    (∫ A, (deterministic B (regular n) t + ideal.op (fluctuation n t A)) *
      (deterministic B (regular n) t + ideal.op (fluctuation n t A))
      ∂distributionAt n t) = 1 := by
  have h := square n ht
  exact sample_involution hk (h.local_bound fun _ => ht) h.factored
    (h.twists (fun _ => ht) hk) _

theorem averaged_drift (ht : 0 ≤ t) (a b : ℂ) (Z : Op Space) :
    (∫ A, Cauchy.combined n a b Z (Cauchy.av (rotor B A)) ∂distributionAt n t) =
      (∫ A, flow Z (deterministic B (regular n) t + ideal.op (fluctuation n t A))
        ∂distributionAt n t) + Square.correction (deterministic B (regular n) t) Z n := by
  have h := square n ht
  unfold deterministic fluctuation
  rw [regular_of_nonneg n ht]
  exact sample_drift hk (h.local_bound fun _ => ht) h.factored
    (h.twists (fun _ => ht) hk) a b Z

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

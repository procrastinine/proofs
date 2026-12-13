import Kpz.Profile.ScatterRTTTransport
import Kpz.Profile.ScatterFusionLimit

/-!
# RTT at fusion

Inside the open strip, invertible similarity transports the RTT
relations of the two shifted rectangular factors. The unitary
formula has a continuous numerator at the endpoint, so the same
relations hold there.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Filter Topology
open scoped MatrixOrder ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A B : Matrix ι ι ℂ} {r : ℝ}

lemma shifted_constant (ha : A * A = ((r : ℂ)^2) • 1)
    (hb : B * B = ((r : ℂ)^2) • 1) (t : ℝ) :
    (A + ((t:ℂ)/2) • 1) * (B + (-((t:ℂ)/2)) • 1) =
      -(fusionEven (A+B) r 0 t + fusionOdd (A+B) ((A+B + (t : ℂ) • 1) * (A-B)) 0) := by
  simp only [fusionEven, fusionOdd, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, ha, hb]
  push_cast
  module

namespace RectangleModule

variable {d a s : ℕ} [NeZero d] (R : RectangleModule ι d a s)
  (ha₀ : 1 ≤ a) (ha : a < d)

def fusionConstant (t : ℝ) :=
  flatten.symm (-(fusionNumerator R.totalSpin R.relativeSpin (halfWidth a s) 0 t))

def shiftedConstant (t : ℝ) :=
  (R.pairA + ((t:ℂ)/2) • 1) * (R.pairB + (-((t:ℂ)/2)) • 1)

lemma shiftedConstant_eq (ha : a ≤ d) (t : ℝ) :
    flatten (R.shiftedConstant t) =
      -(fusionEven R.totalSpin (halfWidth a s) 0 t +
        fusionOdd R.totalSpin ((R.totalSpin + (t : ℂ) • 1) * R.relativeSpin) 0) := by
  rw [shiftedConstant, map_mul, map_add, map_add, map_smul, map_smul, map_one,
    totalSpin, pairZ, relativeSpin, pairY, map_add, map_sub]
  apply shifted_constant
  · rw [← map_mul, (R.pairA_quadratic ha).square, map_smul, map_one]
  rw [← map_mul, (R.pairB_quadratic ha).square, map_smul, map_one]

lemma shifted_RTT (ha : a ≤ d) (t : ℝ) : RTT R.pairZ (R.shiftedConstant t) := by
  have h₁ : Brackets R.pairA R.pairA := (R.evaluation ha).bracket.extend (auxHom ι ι)
  have h₂ : Brackets R.pairB R.pairB := (R.evaluation ha).bracket.extend (siteHom ι ι)
  have h₃ : Independent R.pairA R.pairB := fun i j k l =>
    aux_site_comm (R.centered i j) (R.centered k l)
  have hp := product_RTT (h₁.add_scalar ((t:ℂ)/2)) (h₂.add_scalar (-((t:ℂ)/2)))
    (((h₃.add_scalar _).symm.add_scalar _).symm)
  have he : R.pairA + ((t:ℂ)/2) • 1 + (R.pairB + (-((t:ℂ)/2)) • 1) = R.pairZ := by
    rw [add_add_add_comm, neg_smul, add_neg_cancel, add_zero, pairZ]
  rw [he] at hp
  exact hp

include ha₀ ha in
lemma interior_RTT {t : ℝ} (ht : |t| < 1) : RTT R.pairZ (R.fusionConstant t) := by
  have ht' : |(t : ℂ).re| < 1 := ht
  have hP := R.exchange_posDef ha₀ ha ht'
  have hV : (auxHom (ι × ι) (Fin d) (R.exchangeMatrix ha₀ ha ht')).PosDef :=
    hP.kronecker Matrix.PosDef.one
  refine (R.shifted_RTT ha.le t).transport (sqrt_unit hP) ?_ ?_
  · apply flatten_intertwines
    rw [← sqrt_lift hP]
    exact ((R.exchange_commutes ha₀ ha ht').cfcₙ_nnreal NNReal.sqrt).eq
  apply flatten_intertwines
  rw [← sqrt_lift hP, R.shiftedConstant_eq ha.le, fusionConstant, AlgEquiv.apply_symm_apply,
    Matrix.mul_neg, Matrix.neg_mul, fusion_similarity (t := t) hV
      (R.exchange_commutes ha₀ ha ht') (R.total_hermitian ha.le) (R.anticommutation ha.le)
      (R.total_gap ha₀ ha) ht (R.exchange_transport ha₀ ha ht')]

include ha₀ ha in
lemma numerator_limit :
    Tendsto (fun t : ℝ => fusionNumerator R.totalSpin R.relativeSpin (halfWidth a s) 0 t)
      (𝓝[<] (1:ℝ)) (𝓝 (fusionNumerator R.totalSpin R.relativeSpin (halfWidth a s) 0 1)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun t : ℝ => (halfWidth a s + 1/4) * Real.sqrt |t^2 - (1:ℝ)^2|)
      (𝓝[<] (1:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => (halfWidth a s + 1/4) * Real.sqrt |t^2 - (1:ℝ)^2|) :=
      by fun_prop
    simpa using (hc.continuousWithinAt (s := Set.Iio 1) (x := 1)).tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hs
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (show (-1 : ℝ) < 1 by norm_num))] with t hu hl
  exact fusionNumerator_modulus (R.total_hermitian ha.le) (R.total_gap ha₀ ha)
    (R.relativeSpin_norm ha.le) (abs_lt.mpr ⟨hl, hu⟩).le (by simp) 0

include ha₀ ha in
theorem endpoint_RTT : RTT R.pairZ (R.fusionConstant 1) := by
  apply RTT.pointwise_limit (l := 𝓝[<] (1 : ℝ)) (M := R.fusionConstant)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show (-1 : ℝ) < 1 by norm_num))] with t hu hl
    exact R.interior_RTT ha₀ ha (abs_lt.mpr ⟨hl,hu⟩)
  intro i j
  have h := (R.numerator_limit ha₀ ha).neg
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_pi_nhds.mpr
  intro y
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h (x,i)) (y,j)

end RectangleModule

end Kpz.Profile.Scatter
